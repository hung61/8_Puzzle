import itertools
import math
import queue
import random
import sys
import threading
import time
import tkinter as tk
from collections import deque
from tkinter import ttk

GOAL = (1, 2, 3, 4, 5, 6, 7, 8, 0)
DEFAULT_INITIAL = (1, 2, 3, 4, 0, 6, 7, 5, 8)

MOVE_LABEL = {"Up": "↑ Up", "Down": "↓ Down", "Left": "← Left", "Right": "→ Right"}

def is_solvable(state):
    tiles = [t for t in state if t != 0]
    inversions = sum(1 for i in range(len(tiles)) for j in range(i + 1, len(tiles)) if tiles[i] > tiles[j])
    return inversions % 2 == 0

def random_state():
    while True:
        cells = list(range(9))
        random.shuffle(cells)
        state = tuple(cells)
        if state != GOAL and is_solvable(state):
            return state

class Node:
    def __init__(self, state, parent=None, action=None, path_cost=0):
        self.state = state
        self.parent = parent
        self.action = action
        self.path_cost = path_cost
        self.f = 0

class Problem:
    def __init__(self, initial_state, goal_condition, actions, result, step_cost):
        self.initial_state = initial_state
        self.goal_condition = goal_condition
        self.actions = actions
        self.result = result
        self.step_cost = step_cost
        self.trace = []

    def is_goal(self, state):
        return self.goal_condition(state)

def make_actions(state):
    r, c = divmod(state.index(0), 3)
    acts = []
    if r > 0:
        acts.append("Up")
    if r < 2:
        acts.append("Down")
    if c > 0:
        acts.append("Left")
    if c < 2:
        acts.append("Right")
    return acts

def make_result(state, action):
    delta = {"Up": -3, "Down": 3, "Left": -1, "Right": 1}[action]
    i = state.index(0)
    s = list(state)
    s[i], s[i + delta] = s[i + delta], s[i]
    return tuple(s)

def make_results(state, action):
    r, c = divmod(state.index(0), 3)
    room = {"Up": r, "Down": 2 - r, "Left": c, "Right": 2 - c}[action]
    results = [make_result(state, action)]
    if room >= 2:
        results.append(make_result(results[0], action))
    return results

def make_step_cost(state, action):
    return {"Up": 1, "Down": 1, "Left": 2, "Right": 2}[action]

def child_node(problem, parent, action):
    new_state = problem.result(parent.state, action)
    cost = parent.path_cost + problem.step_cost(parent.state, action)
    return Node(new_state, parent, action, cost)

def solution_states(node):
    path = []
    while node is not None:
        path.append(node.state)
        node = node.parent
    path.reverse()
    return path

def solution_actions(node):
    actions = []
    while node.parent is not None:
        actions.append(node.action)
        node = node.parent
    actions.reverse()
    return actions

def belief_from_pattern(pattern):
    holes = [i for i, v in enumerate(pattern) if v is None]
    missing = [v for v in range(9) if v not in pattern]
    belief = []
    for perm in itertools.permutations(missing):
        state = list(pattern)
        for i, v in zip(holes, perm):
            state[i] = v
        if is_solvable(state):
            belief.append(tuple(state))
    return frozenset(belief)

def move_or_stay(state, action):
    return make_result(state, action) if action in make_actions(state) else state

def belief_actions(belief):
    return ["Up", "Down", "Left", "Right"]

def belief_result(belief, action):
    return frozenset(move_or_stay(s, action) for s in belief)

def belief_is_goal(belief):
    return all(s == GOAL for s in belief)

def can_reach_single_state(belief):
    return len({s.index(0) for s in belief}) == len(belief)

def solution(node):
    return solution_states(node), [None] + solution_actions(node)

def belief_pattern(belief):
    cells = [{s[i] for s in belief} for i in range(9)]
    return tuple(c.pop() if len(c) == 1 else None for c in cells)

class Queue:
    def __init__(self):
        self.items, self.states = deque(), set()

    def enqueue(self, node):
        self.items.append(node)
        self.states.add(node.state)

    def dequeue(self):
        node = self.items.popleft()
        self.states.discard(node.state)
        return node

    def is_empty(self):
        return not self.items

    def __contains__(self, node):
        return node.state in self.states

class Stack:
    def __init__(self):
        self.items = []

    def push(self, node):
        self.items.append(node)

    def pop(self):
        return self.items.pop()

    def is_empty(self):
        return not self.items

def partial_bfs(problem):
    node = Node(problem.initial_state)
    if problem.is_goal(node.state):
        return solution(node), 0
    frontier = Queue()
    frontier.enqueue(node)
    explored = set()
    while not frontier.is_empty():
        if len(explored) >= PARTIAL_MAX_NODES:
            return "cutoff", len(explored)
        node = frontier.dequeue()
        explored.add(node.state)
        problem.trace.append(node)
        for action in problem.actions(node.state):
            child = child_node(problem, node, action)
            if child.state not in explored and child not in frontier:
                if problem.is_goal(child.state):
                    return solution(child), len(explored)
                frontier.enqueue(child)
    return "failure", len(explored)

def partial_dfs(problem):
    frontier = Stack()
    frontier.push(Node(problem.initial_state))
    explored = set()
    expanded = 0
    while not frontier.is_empty():
        if expanded >= PARTIAL_MAX_NODES:
            return "cutoff", expanded
        node = frontier.pop()
        if problem.is_goal(node.state):
            return solution(node), expanded
        explored.add(node.state)
        expanded += 1
        problem.trace.append(node)
        for action in problem.actions(node.state):
            child = child_node(problem, node, action)
            if child.state not in explored:
                frontier.push(child)
    return "failure", expanded

PARTIAL_SEARCHERS = {"BFS": partial_bfs, "DFS": partial_dfs}
PARTIAL_MAX_NODES = 200000
MODES = ("Fully observable", "Partially observable", "Sensorless")
FULL, PARTIAL, SENSORLESS = MODES
DEFAULT_PARTIAL = (None, 2, 3, None, 5, 6, None, None, None)
UNKNOWN_COLOR = "#9ca3af"
BLOCKED_BORDER = "#6b7280"
HINT_FULL = "Click a cell, then press 0-8 (0 = blank)\nA number already on the board is swapped"
HINT_PARTIAL = ("Click a cell, then press 0-8 (0 = blank)\n"
                "A number already on the board moves here\nPress Delete to make the cell ?")

class PlanNode:
    def __init__(self, state, action=None, kids=None):
        self.state = state
        self.action = action
        self.kids = kids or []
        self.collapsed = False
        self.x = self.y = 0

def build_plan_tree(state, plan):
    if plan == []:
        return PlanNode(state)
    action, conditional_plan = plan
    return PlanNode(state, action, [build_plan_tree(s, p) for s, p in conditional_plan.items()])

def count_plan_nodes(node):
    return 1 + sum(count_plan_nodes(kid) for kid in node.kids)

def plan_height(node):
    return 1 + max(plan_height(kid) for kid in node.kids) if node.kids else 0

def bfs(problem):
    node = Node(problem.initial_state)
    if problem.is_goal(node.state):
        return node, 0
    frontier = deque([node])
    in_frontier = {node.state}
    explored = set()
    expanded = 0
    while frontier:
        node = frontier.popleft()
        in_frontier.discard(node.state)
        explored.add(node.state)
        expanded += 1
        for action in problem.actions(node.state):
            child = child_node(problem, node, action)
            if child.state not in explored and child.state not in in_frontier:
                if problem.is_goal(child.state):
                    return child, expanded
                frontier.append(child)
                in_frontier.add(child.state)
    return None, expanded

def dfs(problem):
    frontier = [Node(problem.initial_state)]
    explored = set()
    expanded = 0
    while frontier:
        node = frontier.pop()
        if problem.is_goal(node.state):
            return node, expanded
        explored.add(node.state)
        expanded += 1
        for action in problem.actions(node.state):
            child = child_node(problem, node, action)
            if child.state not in explored:
                frontier.append(child)
    return None, expanded

class PriorityQueue:
    def __init__(self, order):
        self.order = order
        self.nodes = []

    def insert(self, node):
        self.nodes.append(node)

    def pop(self):
        best = min(self.nodes, key=self.order)
        self.nodes.remove(best)
        return best

    def find(self, state):
        for node in self.nodes:
            if node.state == state:
                return node
        return None

    def remove(self, node):
        self.nodes.remove(node)

    def is_empty(self):
        return len(self.nodes) == 0

    def __contains__(self, state):
        return self.find(state) is not None

def ucs(problem):
    node = Node(problem.initial_state, path_cost=0)
    frontier = PriorityQueue(order=lambda n: n.path_cost)
    frontier.insert(node)
    explored = set()
    expanded = 0
    while not frontier.is_empty():
        node = frontier.pop()
        if problem.is_goal(node.state):
            return node, expanded
        explored.add(node.state)
        expanded += 1
        for action in problem.actions(node.state):
            child = child_node(problem, node, action)
            if child.state not in explored and child.state not in frontier:
                frontier.insert(child)
            elif child.state in frontier:
                existing = frontier.find(child.state)
                if existing.path_cost > child.path_cost:
                    frontier.remove(existing)
                    frontier.insert(child)
    return None, expanded

def h_misplaced(node):
    return sum(1 for i, tile in enumerate(node.state) if tile != 0 and tile != GOAL[i])

def h_manhattan(node):
    total = 0
    for i, tile in enumerate(node.state):
        if tile != 0:
            r1, c1 = divmod(i, 3)
            r2, c2 = divmod(GOAL.index(tile), 3)
            total += abs(r1 - r2) + abs(c1 - c2)
    return total

HEURISTICS = {"Misplaced tiles": h_misplaced, "Manhattan distance": h_manhattan}

def gbfs(problem, h):
    node = Node(problem.initial_state)
    frontier = PriorityQueue(order=h)
    frontier.insert(node)
    explored = set()
    expanded = 0
    while not frontier.is_empty():
        node = frontier.pop()
        if problem.is_goal(node.state):
            return node, expanded
        explored.add(node.state)
        expanded += 1
        for action in problem.actions(node.state):
            child = child_node(problem, node, action)
            if child.state not in explored and child.state not in frontier:
                frontier.insert(child)
            elif child.state in frontier:
                existing = frontier.find(child.state)
                if h(child) < h(existing):
                    frontier.remove(existing)
                    frontier.insert(child)
    return None, expanded

def g(node):
    return node.path_cost

def astar(problem, h):
    def f(node):
        return g(node) + h(node)

    node = Node(problem.initial_state)
    frontier = PriorityQueue(order=f)
    frontier.insert(node)
    explored = set()
    expanded = 0
    while not frontier.is_empty():
        node = frontier.pop()
        if problem.is_goal(node.state):
            return node, expanded
        explored.add(node.state)
        expanded += 1
        for action in problem.actions(node.state):
            child = child_node(problem, node, action)
            if child.state not in explored and child.state not in frontier:
                frontier.insert(child)
            elif child.state in frontier:
                existing = frontier.find(child.state)
                if f(child) < f(existing):
                    frontier.remove(existing)
                    frontier.insert(child)
    return None, expanded

def rbfs(problem, h):
    expanded = [0]

    def rbfs_recursive(node, f_limit):
        if problem.is_goal(node.state):
            return node, node.f

        successors = [child_node(problem, node, action) for action in problem.actions(node.state)]
        expanded[0] += 1
        if not successors:
            return None, float("inf")

        for child in successors:
            child.f = max(child.path_cost + h(child), node.f)

        while True:
            successors.sort(key=lambda n: n.f)
            best = successors[0]
            if best.f > f_limit:
                return None, best.f
            alternative = successors[1].f if len(successors) > 1 else float("inf")
            result, best.f = rbfs_recursive(best, min(f_limit, alternative))

            if result is not None:
                return result, best.f

    root = Node(problem.initial_state)
    root.f = h(root)
    result, _ = rbfs_recursive(root, float("inf"))
    return result, expanded[0]

def hill_climbing(problem, h):
    def value(node):
        return -h(node)

    current = Node(problem.initial_state)
    expanded = 0
    while True:
        expanded += 1
        successors = [child_node(problem, current, action) for action in problem.actions(current.state)]
        neighbor = max(successors, key=value)

        if value(neighbor) <= value(current):
            return current, expanded

        current = neighbor

def schedule(t, T_0, alpha):
    T = T_0 * alpha ** (t - 1)
    if T < SA_T_MIN:
        return 0
    return T

def simulated_annealing(problem, h, T_0, alpha):
    def value(node):
        return -h(node)

    current = Node(problem.initial_state)
    expanded = 0
    for t in itertools.count(1):
        T = schedule(t, T_0, alpha)

        if T == 0:
            return current, expanded

        expanded += 1
        next_node = child_node(problem, current, random.choice(problem.actions(current.state)))
        delta = value(next_node) - value(current)

        if delta > 0:
            current = next_node
        else:
            p = math.exp(delta / T)
            r = random.uniform(0, 1)
            if r < p:
                current = next_node

def local_beam_search(problem, h, k):
    def value(node):
        return -h(node)

    states = [Node(random_state()) for _ in range(k)]
    expanded = 0
    for _ in range(BEAM_MAX_ITER):
        for node in states:
            if problem.is_goal(node.state):
                return node, expanded

        successors = []
        for node in states:
            expanded += 1
            for action in problem.actions(node.state):
                successors.append(child_node(problem, node, action))

        if not successors:
            return None, expanded

        states = sorted(successors, key=value, reverse=True)[:k]
    return None, expanded

def and_or_search(problem):
    expanded = [0]

    def or_search(state, problem, path):
        if problem.is_goal(state):
            return []
        if state in path:
            return FAILURE
        if len(path) >= depth_limit:
            return FAILURE

        expanded[0] += 1
        for action in problem.actions(state):
            plan = and_search(problem.result(state, action), problem, path + [state])
            if plan != FAILURE:
                return [action, plan]
        return FAILURE

    def and_search(states, problem, path):
        conditional_plan = {}
        for state in states:
            plan = or_search(state, problem, path)
            if plan == FAILURE:
                return FAILURE
            conditional_plan[state] = plan
        return conditional_plan

    for depth_limit in range(1, AND_OR_MAX_DEPTH + 1):
        plan = or_search(problem.initial_state, problem, [])
        if plan != FAILURE:
            return plan, expanded[0]
    return FAILURE, expanded[0]

def dls(problem, limit):
    expanded = [0]
    def recursive_dls(node, limit):
        if problem.is_goal(node.state):
            return node
        elif limit == 0:
            return "cutoff"
        else:
            expanded[0] += 1
            cutoff_occurred = False
            for action in problem.actions(node.state):
                child = child_node(problem, node, action)
                result = recursive_dls(child, limit - 1)
                if result == "cutoff":
                    cutoff_occurred = True
                elif result is not None:
                    return result
            if cutoff_occurred:
                return "cutoff"
            else:
                return None

    result = recursive_dls(Node(problem.initial_state), limit)
    return result, expanded[0]

def ids(problem):
    total_expanded = 0
    for depth in itertools.count(0):
        result, expanded = dls(problem, depth)
        total_expanded += expanded
        if result != "cutoff":
            return result, total_expanded

class CSP:
    def __init__(self):
        self.variables = range(9)
        self.domain = range(9)
        self.events, self.rejected = [], {}
        self.expanded = self.backtracks = 0
        self.domains = {var: list(self.domain) for var in self.variables}

    def reject(self, value, reason):
        self.rejected.setdefault(reason, []).append(value)

    def record(self, kind, assignment, var=None, value=None, note=""):
        self.backtracks += kind == "remove"
        pattern = tuple(assignment.get(v) for v in self.variables)
        self.events.append((kind, var, value, pattern, self.rejected, note))
        self.rejected = {}

def select_unassigned_variable(assignment, csp):
    return next(var for var in csp.variables if var not in assignment)

def order_domain_values(var, assignment, csp):
    return random.sample(csp.domains[var], len(csp.domains[var]))

def is_consistent(var, value, assignment, csp):
    if (value == 0) != (var == 8):
        csp.reject(value, "blank cell")
        return False
    if value in assignment.values():
        csp.reject(value, "used")
        return False
    if value == 0:
        return True
    r, c = divmod(var, 3)
    if c > 0 and var - 1 in assignment and value != assignment[var - 1] + 1:
        csp.reject(value, "row +1")
        return False
    if r > 0 and var - 3 in assignment and value != assignment[var - 3] + 3:
        csp.reject(value, "column +3")
        return False
    return True

def backtracking_search(csp):
    return backtrack({}, csp)

def backtrack(assignment, csp):
    if len(assignment) == len(csp.variables):
        return assignment
    var = select_unassigned_variable(assignment, csp)
    csp.expanded += 1
    for value in order_domain_values(var, assignment, csp):
        if is_consistent(var, value, assignment, csp):
            assignment[var] = value
            csp.record("assign", assignment, var, value)
            result = backtrack(assignment, csp)
            if result != FAILURE:
                return result
            del assignment[var]
            csp.record("remove", assignment, var, value)
    return FAILURE

def forward_checking_search(csp):
    return backtrack_fc({}, csp)

def backtrack_fc(assignment, csp):
    if len(assignment) == len(csp.variables):
        return assignment
    var = select_unassigned_variable(assignment, csp)
    csp.expanded += 1
    for value in order_domain_values(var, assignment, csp):
        if is_consistent(var, value, assignment, csp):
            assignment[var] = value
            added = {}
            inferences = inference(csp, var, value, assignment)
            csp.record("assign", assignment, var, value, inference_note(csp, inferences))
            if inferences != FAILURE:
                add_inferences(csp, inferences)
                added = inferences
                result = backtrack_fc(assignment, csp)
                if result != FAILURE:
                    return result
            del assignment[var]
            remove_inferences(csp, added)
            csp.record("remove", assignment, var, value)
    return FAILURE

def inference(csp, var, value, assignment):
    inferences = {}
    kept = csp.rejected
    for other in csp.variables:
        if other in assignment:
            continue
        csp.rejected = {}
        removed = [v for v in csp.domains[other] if not is_consistent(other, v, {var: value}, csp)]
        if len(removed) == len(csp.domains[other]):
            csp.rejected = kept
            csp.wiped = other
            return FAILURE
        inferences[other] = removed
    csp.rejected = kept
    return inferences

def add_inferences(csp, inferences):
    for var, values in inferences.items():
        csp.domains[var] = [v for v in csp.domains[var] if v not in values]

def remove_inferences(csp, inferences):
    for var, values in inferences.items():
        csp.domains[var] = sorted(csp.domains[var] + values)

def inference_note(csp, inferences):
    if inferences == FAILURE:
        return f"FC: X{csp.wiped} has no value left"
    forced = []
    for var, removed in inferences.items():
        left = [v for v in csp.domains[var] if v not in removed]
        if len(left) == 1:
            forced.append(f"X{var}={{{left[0]}}}")
    return "FC: " + ", ".join(forced) if forced else ""

def ac3_search(csp):
    node_consistency(csp)
    ac3(csp)
    return backtracking_search(csp)

def node_consistency(csp):
    for var in csp.variables:
        csp.domains[var] = [v for v in csp.domains[var] if (v == 0) == (var == 8)]

def neighbors(csp, var):
    return [other for other in csp.variables if other != var]

def constraint(xi, x, xj, y):
    if x == y:
        return False
    if x == 0 or y == 0:
        return True
    (a, va), (b, vb) = sorted([(xi, x), (xj, y)])
    if b == a + 1 and a % 3 != 2:
        return vb == va + 1
    if b == a + 3:
        return vb == va + 3
    return True

def ac3(csp):
    queue = deque((xi, xj) for xi in csp.variables for xj in neighbors(csp, xi))
    while queue:
        xi, xj = queue.popleft()
        if rm_inconsistent_values(csp, xi, xj):
            left = csp.domains[xi]
            pattern = {v: d[0] for v, d in csp.domains.items() if len(d) == 1}
            csp.record("revise", pattern, xi, xj, f"D(X{xi}) = {{{', '.join(map(str, left))}}}")
            for xk in neighbors(csp, xi):
                queue.append((xk, xi))
    return csp

def rm_inconsistent_values(csp, xi, xj):
    removed = False
    for x in list(csp.domains[xi]):
        if not any(constraint(xi, x, xj, y) for y in csp.domains[xj]):
            csp.domains[xi].remove(x)
            removed = True
    return removed

SEARCHERS = {"BFS": bfs, "DFS": dfs, "UCS": ucs, "DLS": dls, "IDS": ids, "GBFS": gbfs, "A*": astar, "RBFS": rbfs, "Hill climbing": hill_climbing,
             "Simulated annealing": simulated_annealing, "Local beam": local_beam_search,
             "AND-OR": and_or_search, "Backtracking": backtracking_search,
             "Forward checking": forward_checking_search,
             "AC-3": ac3_search}
CSP_ALGOS = ("Backtracking", "Forward checking", "AC-3")
DLS_MAX_LIMIT = 50
SA_T_MIN = 0.01
SA_DEFAULT_T0 = "3"
SA_DEFAULT_ALPHA = "0.9"
BEAM_MAX_ITER = 1000
BEAM_DEFAULT_K = "3"
BEAM_MAX_K = 50
FAILURE = "failure"
AND_OR_MAX_DEPTH = 8
TREE_HGAP = 16
TREE_VGAP = 44
TREE_PAD = 12
TREE_EDGE = "#9ca3af"
TREE_GOAL = "#22c55e"
PAD = 2
TILE_COLOR = "#3b82f6"
BLANK_COLOR = "#e5e7eb"
SELECT_COLOR = "#f59e0b"
CARD_BORDER = "#d1d5db"
CARD_CURRENT = "#f59e0b"
PANEL_BG = "#f3f4f6"

BOARD_CELL = 44
CARD_CELL = 28
CARD_W, CARD_H, GAP = 120, 130, 6
TRACE_W, TRACE_H = 180, 208
TRACE_COLORS = {"start": "#d1d5db", "assign": "#3b82f6", "revise": "#a855f7", "remove": "#ef4444"}
CSP_NOTE = "Builds the goal board cell by cell\n(the initial state is not used)"
PAGE_SIZE = 60

SKIP_FROM = 31

def board_px(cell):
    return 3 * cell + 2 * PAD

def draw_board(canvas, state, cell, tile_color=TILE_COLOR, selected=None):
    canvas.delete("all")
    font = ("Helvetica", max(8, int(cell * 0.45)), "bold")
    for i, value in enumerate(state):
        r, c = divmod(i, 3)
        x0, y0 = PAD + c * cell, PAD + r * cell
        x1, y1 = x0 + cell, y0 + cell
        canvas.create_rectangle(x0, y0, x1, y1, fill=UNKNOWN_COLOR if value is None else BLANK_COLOR if value == 0 else tile_color,
                                outline="white", width=2)
        if value != 0:
            canvas.create_text((x0 + x1) / 2, (y0 + y1) / 2, text="?" if value is None else str(value), fill="white", font=font)
    if selected is not None:
        r, c = divmod(selected, 3)
        x0, y0 = PAD + c * cell + 2, PAD + r * cell + 2
        canvas.create_rectangle(x0, y0, x0 + cell - 4, y0 + cell - 4, outline=SELECT_COLOR, width=3)

class AnimBoard:
    FRAMES = 12

    def __init__(self, parent, cell=110):
        self.cell, self.state, self.busy, self._job = cell, None, False, None
        px = board_px(cell)
        self.cv = tk.Canvas(parent, width=px, height=px, bg=BLANK_COLOR, highlightthickness=0)
        self.tiles = {}

    def _xy(self, idx):
        r, c = divmod(idx, 3)
        return PAD + c * self.cell, PAD + r * self.cell

    def set_state(self, state):
        if self._job:
            self.cv.after_cancel(self._job)
        self._job, self.busy = None, False
        self.cv.delete("all")
        self.tiles.clear()
        self.state = tuple(state)
        font = ("Helvetica", int(self.cell * 0.45), "bold")
        for i, v in enumerate(self.state):
            if v == 0:
                continue
            x, y = self._xy(i)
            rect = self.cv.create_rectangle(x, y, x + self.cell, y + self.cell,
                                            fill=TILE_COLOR, outline="white", width=3)
            txt = self.cv.create_text(x + self.cell / 2, y + self.cell / 2,
                                      text=str(v), fill="white", font=font)
            self.tiles[v] = (rect, txt)

    def slide(self, new_state, ms):
        old = self.state
        b_old, b_new = old.index(0), new_state.index(0)
        tile = old[b_new]
        (x0, y0), (x1, y1) = self._xy(b_new), self._xy(b_old)
        dx, dy = (x1 - x0) / self.FRAMES, (y1 - y0) / self.FRAMES
        self.busy = True

        def tick(n=0):
            if n == self.FRAMES:
                self.state, self._job, self.busy = tuple(new_state), None, False
                return
            for item in self.tiles[tile]:
                self.cv.move(item, dx, dy)
            self._job = self.cv.after(max(1, ms // self.FRAMES), tick, n + 1)
        tick()

class PuzzleApp:
    def __init__(self, root):
        self.root = root
        root.title("8-Puzzle Solver")
        root.geometry("1100x760")
        root.minsize(900, 700)

        self.initial = list(DEFAULT_INITIAL)
        self.partial = list(DEFAULT_PARTIAL)
        self.card_w = CARD_W
        self.selected = None
        self.busy = False
        self._results = queue.Queue()

        self.path_states = []
        self.path_moves = []
        self.cards = {}
        self.page = 0
        self._lo = 0
        self.shown = 0
        self.current = None
        self._cols = 1
        self.playing, self.pos, self._job = False, 0, None
        self.plan_root, self.levels, self.tree_widgets, self._slot = None, 0, [], 0
        self.events = []

        self._build_ui()
        self._redraw_initial()
        self.reset()
        root.bind("<Key>", self._on_key)
        root.bind_all("<MouseWheel>", self._on_wheel)
        root.bind_all("<Button-4>", self._on_wheel)
        root.bind_all("<Button-5>", self._on_wheel)

    def _build_ui(self):
        self.root.columnconfigure(0, weight=0)
        self.root.columnconfigure(1, weight=1)
        self.root.rowconfigure(0, weight=1)

        sidebar = ttk.Frame(self.root, padding=8)
        sidebar.grid(row=0, column=0, sticky="ns")
        self._build_board_panel(sidebar)
        self._build_control_panel(sidebar)
        self._build_path_panel(self.root)
        self._build_tree_panel(self.root)

        self.status_var = tk.StringVar()
        ttk.Label(self.root, textvariable=self.status_var, relief="sunken", anchor="w",
                  padding=(8, 3)).grid(row=1, column=0, columnspan=2, sticky="ew")

    def _build_board_panel(self, parent):
        g1 = ttk.Frame(parent, padding=8, relief="groove", borderwidth=2)
        g1.pack(fill="x")

        boards = ttk.Frame(g1)
        boards.pack()
        size = board_px(BOARD_CELL)

        self.initial_label = ttk.Label(boards, text="Initial")
        self.initial_label.grid(row=0, column=0)
        ttk.Label(boards, text="Goal").grid(row=0, column=1)
        self.initial_canvas = tk.Canvas(boards, width=size, height=size, highlightthickness=0)
        self.initial_canvas.grid(row=1, column=0, padx=(0, 10), pady=4)
        self.initial_canvas.bind("<Button-1>", self._on_board_click)
        goal_canvas = tk.Canvas(boards, width=size, height=size, highlightthickness=0)
        goal_canvas.grid(row=1, column=1, pady=4)
        draw_board(goal_canvas, GOAL, BOARD_CELL)

        self.hint_label = ttk.Label(g1, text=HINT_FULL,
                                    justify="left", foreground="#555555")
        self.hint_label.pack(anchor="w", pady=(2, 6))
        self.beam_note = ttk.Label(g1, foreground="#555555")
        self.random_btn = ttk.Button(g1, text="Random", command=self._on_random)
        self.random_btn.pack(fill="x")

    def _build_control_panel(self, parent):
        g2 = ttk.Frame(parent, padding=8, relief="groove", borderwidth=2)
        g2.pack(fill="x", pady=(8, 0))

        mode_row = ttk.Frame(g2)
        mode_row.pack(fill="x", pady=(0, 6))
        ttk.Label(mode_row, text="Mode:").pack(side="left")
        self.mode_box = ttk.Combobox(mode_row, values=MODES, state="readonly", width=19)
        self.mode_box.current(0)
        self.mode_box.pack(side="left", padx=(8, 0), fill="x", expand=True)
        self.mode_box.bind("<<ComboboxSelected>>", self._on_mode_change)

        row = ttk.Frame(g2)
        row.pack(fill="x")
        ttk.Label(row, text="Algorithm:").pack(side="left")
        self.algo_box = ttk.Combobox(row, values=tuple(SEARCHERS), state="readonly", width=12)
        self.algo_box.current(0)
        self.algo_box.pack(side="left", padx=(8, 0), fill="x", expand=True)
        self.algo_box.bind("<<ComboboxSelected>>", self._on_algo_change)

        self.limit_row = ttk.Frame(g2)
        ttk.Label(self.limit_row, text="Limit:").pack(side="left")
        self.limit_var = tk.StringVar(value="5")
        self.limit_box = ttk.Spinbox(self.limit_row, from_=0, to=DLS_MAX_LIMIT, increment=1, width=12,
                                     textvariable=self.limit_var, validate="key",
                                     validatecommand=(self.root.register(lambda v: v == "" or v.isdigit()), "%P"))
        self.limit_box.pack(side="left", padx=(8, 0), fill="x", expand=True)

        self.heur_row = ttk.Frame(g2)
        ttk.Label(self.heur_row, text="Heuristic:").pack(side="left")
        self.heur_box = ttk.Combobox(self.heur_row, values=tuple(HEURISTICS), state="readonly", width=14)
        self.heur_box.current(0)
        self.heur_box.pack(side="left", padx=(8, 0), fill="x", expand=True)
        self.heur_box.bind("<<ComboboxSelected>>", lambda e: self.reset())

        self.sa_row = ttk.Frame(g2)
        ttk.Label(self.sa_row, text="Initial T:").pack(side="left")
        self.t0_var = tk.StringVar(value=SA_DEFAULT_T0)
        self.t0_box = ttk.Entry(self.sa_row, textvariable=self.t0_var, width=6)
        self.t0_box.pack(side="left", padx=(4, 10))
        ttk.Label(self.sa_row, text="Alpha:").pack(side="left")
        self.alpha_var = tk.StringVar(value=SA_DEFAULT_ALPHA)
        self.alpha_box = ttk.Entry(self.sa_row, textvariable=self.alpha_var, width=6)
        self.alpha_box.pack(side="left", padx=(4, 0))

        self.beam_row = ttk.Frame(g2)
        ttk.Label(self.beam_row, text="k:").pack(side="left")
        self.k_var = tk.StringVar(value=BEAM_DEFAULT_K)
        self.k_box = ttk.Spinbox(self.beam_row, from_=1, to=BEAM_MAX_K, increment=1, width=12,
                                 textvariable=self.k_var, validate="key",
                                 validatecommand=(self.root.register(lambda v: v == "" or v.isdigit()), "%P"))
        self.k_box.pack(side="left", padx=(8, 0), fill="x", expand=True)

        self.run_btn = ttk.Button(g2, text="Run", command=self._on_run)
        self.run_btn.pack(fill="x", pady=(8, 0))
        btns = ttk.Frame(g2)
        btns.pack(fill="x", pady=(4, 0))
        btns.columnconfigure((0, 1), weight=1)
        self.step_btn = ttk.Button(btns, text="Step", command=self._on_step)
        self.step_btn.grid(row=0, column=0, sticky="ew", padx=(0, 2))
        self.reset_btn = ttk.Button(btns, text="Reset", command=lambda: self.reset())
        self.reset_btn.grid(row=0, column=1, sticky="ew", padx=(2, 0))

        res = ttk.LabelFrame(g2, text="Results", padding=6)
        res.pack(fill="x", pady=(10, 0))
        res.columnconfigure(1, weight=1)
        self.time_var, self.cost_var = tk.StringVar(), tk.StringVar()
        self.nodes_var, self.step_var = tk.StringVar(), tk.StringVar()
        self.plan_var = tk.StringVar()
        self.backtracks_var = tk.StringVar()
        self.res_rows = []
        for r, (name, var) in enumerate((("Time:", self.time_var), ("Cost:", self.cost_var),
                                         ("Nodes expanded:", self.nodes_var), ("Step:", self.step_var),
                                         ("Plan nodes:", self.plan_var), ("Backtracks:", self.backtracks_var))):
            name_lbl = ttk.Label(res, text=name)
            name_lbl.grid(row=r, column=0, sticky="w")
            val_lbl = ttk.Label(res, textvariable=var, anchor="e")
            val_lbl.grid(row=r, column=1, sticky="e", padx=(12, 0))
            self.res_rows.append((name_lbl, val_lbl))
        for row in self.res_rows[4:]:
            for w in row:
                w.grid_remove()

    def _build_stage(self, parent):
        stage = ttk.Frame(parent, padding=8, relief="groove", borderwidth=2)
        stage.grid(row=0, column=0, sticky="ew", pady=(0, 8))
        self.board = AnimBoard(stage, cell=60)
        self.board.cv.pack()
        self.move_var = tk.StringVar()
        ttk.Label(stage, textvariable=self.move_var, font=("Helvetica", 11, "bold")).pack(pady=(6, 0))
        bar = ttk.Frame(stage)
        bar.pack(pady=4)
        ttk.Button(bar, text="Back", command=lambda: self._step(-1)).pack(side="left")
        ttk.Label(bar, text="Speed").pack(side="left", padx=(14, 4))
        self.speed = tk.DoubleVar(value=450)
        ttk.Scale(bar, from_=850, to=50, variable=self.speed, length=140).pack(side="left")
        self.skip_btn = ttk.Button(bar, text="Skip", command=self._skip)

    def _build_path_panel(self, parent):
        self.path_group = ttk.Frame(parent)
        self.path_group.grid(row=0, column=1, sticky="nsew", padx=(0, 8), pady=(8, 0))
        self.path_group.rowconfigure(1, weight=1)
        self.path_group.columnconfigure(0, weight=1)
        self._build_stage(self.path_group)

        self.film = ttk.Frame(self.path_group, padding=8, relief="groove", borderwidth=2)
        self.film.grid(row=1, column=0, sticky="nsew")
        self.film.rowconfigure(1, weight=1)
        self.film.columnconfigure(0, weight=1)

        self.pager = ttk.Frame(self.film)
        self.pager.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 4))
        self.page_var = tk.StringVar()
        for text, cmd in (("<<", lambda: self._goto_page(0)), ("<", lambda: self._goto_page(self.page - 1))):
            ttk.Button(self.pager, text=text, width=3, command=cmd).pack(side="left", padx=(0, 2))
        ttk.Label(self.pager, textvariable=self.page_var).pack(side="left", padx=8)
        for text, cmd in ((">>", lambda: self._goto_page(self._last_page())),
                          (">", lambda: self._goto_page(self.page + 1))):
            ttk.Button(self.pager, text=text, width=3, command=cmd).pack(side="right", padx=(2, 0))
        self.pager.grid_remove()

        self.path_canvas = tk.Canvas(self.film, bg=PANEL_BG, highlightthickness=0, yscrollincrement=20)
        vsb = ttk.Scrollbar(self.film, orient="vertical", command=self.path_canvas.yview)
        self.path_canvas.configure(yscrollcommand=vsb.set)
        self.path_canvas.grid(row=1, column=0, sticky="nsew")
        vsb.grid(row=1, column=1, sticky="ns")

        self.path_inner = tk.Frame(self.path_canvas, bg=PANEL_BG)
        self.inner_id = self.path_canvas.create_window((0, 0), window=self.path_inner, anchor="nw")
        self.path_inner.bind("<Configure>",
                             lambda e: self.path_canvas.configure(scrollregion=self.path_canvas.bbox("all")))
        self.path_canvas.bind("<Configure>", self._on_path_resize)

        self.empty_label = tk.Label(self.path_inner, bg=PANEL_BG, fg="#6b7280",
                                    text="No path yet. Press Run or Step")

    def _build_tree_panel(self, parent):
        self.tree_group = ttk.Frame(parent, padding=8, relief="groove", borderwidth=2)
        self.tree_group.grid(row=0, column=1, sticky="nsew", padx=(0, 8), pady=(8, 0))
        self.tree_group.rowconfigure(0, weight=1)
        self.tree_group.columnconfigure(0, weight=1)

        self.tree_canvas = tk.Canvas(self.tree_group, bg=PANEL_BG, highlightthickness=0,
                                     yscrollincrement=20, xscrollincrement=20)
        vsb = ttk.Scrollbar(self.tree_group, orient="vertical", command=self.tree_canvas.yview)
        hsb = ttk.Scrollbar(self.tree_group, orient="horizontal", command=self.tree_canvas.xview)
        self.tree_canvas.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        self.tree_canvas.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        self.tree_group.grid_remove()

    def _visible_kids(self, node, depth):
        if node.collapsed or depth + 1 >= self.levels:
            return []
        return node.kids

    def _layout(self, node, depth):
        kids = self._visible_kids(node, depth)
        if not kids:
            node.x = TREE_PAD + self._slot * (CARD_W + TREE_HGAP) + CARD_W / 2
            self._slot += 1
        else:
            for kid in kids:
                self._layout(kid, depth + 1)
            node.x = (kids[0].x + kids[-1].x) / 2
        node.y = TREE_PAD + depth * (CARD_H + TREE_VGAP)

    def _draw_edges(self, node, depth):
        kids = self._visible_kids(node, depth)
        if not kids:
            return
        cv = self.tree_canvas
        y0 = node.y + CARD_H
        ymid = y0 + TREE_VGAP / 2
        cv.create_line(node.x, y0, node.x, ymid, fill=TREE_EDGE, width=2)
        if len(kids) > 1:
            cv.create_line(kids[0].x, ymid, kids[-1].x, ymid, fill=TREE_EDGE, width=2)
            cv.create_text(node.x + 6, ymid - 2, text="AND", anchor="sw", fill="#6b7280", font=("Helvetica", 8, "bold"))
        for kid in kids:
            cv.create_line(kid.x, ymid, kid.x, kid.y, fill=TREE_EDGE, width=2)
            self._draw_edges(kid, depth + 1)

    def _make_tree_card(self, node, depth, kids):
        goal = node.action is None
        card = tk.Frame(self.tree_canvas, bg="white", width=CARD_W, height=CARD_H,
                        highlightthickness=2, highlightbackground=TREE_GOAL if goal else CARD_BORDER)
        card.pack_propagate(False)
        px = board_px(CARD_CELL)
        cv = tk.Canvas(card, width=px, height=px, bg="white", highlightthickness=0)
        cv.pack(pady=(6, 2))
        draw_board(cv, node.state, CARD_CELL)
        caption = "Goal" if goal else MOVE_LABEL[node.action]
        if depth == 0:
            caption = f"Start · {caption}"
        if node.kids:
            caption += " ▾" if kids else (" ▸" if node.collapsed else " …")
        lbl = tk.Label(card, text=caption, bg="white", font=("Helvetica", 9))
        lbl.pack()
        for w in (card, cv, lbl):
            w.bind("<Button-1>", lambda e, n=node, d=depth: self._toggle(n, d))
        return card

    def _draw_nodes(self, node, depth):
        kids = self._visible_kids(node, depth)
        card = self._make_tree_card(node, depth, kids)
        self.tree_widgets.append(card)
        self.tree_canvas.create_window(node.x, node.y, window=card, anchor="n", width=CARD_W, height=CARD_H)
        for kid in kids:
            self._draw_nodes(kid, depth + 1)

    def _draw_tree(self):
        self.tree_canvas.delete("all")
        for w in self.tree_widgets:
            w.destroy()
        self.tree_widgets = []
        if self.plan_root is None:
            self.tree_canvas.create_text(10, 10, anchor="nw", fill="#6b7280", text="No plan yet. Press Run or Step")
            self.tree_canvas.configure(scrollregion=(0, 0, 0, 0))
            return
        self._slot = 0
        self._layout(self.plan_root, 0)
        self._draw_edges(self.plan_root, 0)
        self._draw_nodes(self.plan_root, 0)
        x0, y0, x1, y1 = self.tree_canvas.bbox("all")
        self.tree_canvas.configure(scrollregion=(0, 0, x1 + TREE_PAD, y1 + TREE_PAD))

    def _toggle(self, node, depth):
        if node.kids and depth + 1 < self.levels:
            node.collapsed = not node.collapsed
            self._draw_tree()

    def _load_plan(self, plan, elapsed, nodes_expanded, step_mode):
        self.reset()
        self.plan_root = build_plan_tree(tuple(self.initial), plan)
        self.time_var.set(f"{elapsed * 1000:.2f} ms")
        self.nodes_var.set(nodes_expanded)
        self.plan_var.set(count_plan_nodes(self.plan_root))
        self.levels = 2 if step_mode else plan_height(self.plan_root) + 1
        self._draw_tree()

    def _expand_level(self):
        if self.busy:
            return
        if self.plan_root is None:
            return self._start_search(step_mode=True)
        if self.levels < plan_height(self.plan_root) + 1:
            self.levels += 1
            self._draw_tree()

    def _run_plan(self):
        if self.busy:
            return
        if self.plan_root is None:
            return self._start_search(step_mode=False)
        self.levels = plan_height(self.plan_root) + 1
        self._draw_tree()

    def _mode(self):
        return self.mode_box.get()

    def _pattern(self):
        return self.partial if self._mode() == PARTIAL else [None] * 9

    def _on_mode_change(self, _event=None):
        mode = self._mode()
        self.selected = None
        self.algo_box.configure(values=tuple(SEARCHERS) if mode == FULL else tuple(PARTIAL_SEARCHERS))
        self.algo_box.current(0)
        self.hint_label.configure(text={FULL: HINT_FULL, PARTIAL: HINT_PARTIAL}.get(mode, ""))
        self._on_algo_change()
        self._redraw_initial()

    def _redraw_initial(self):
        cells = self.initial if self._mode() == FULL else self._pattern()
        draw_board(self.initial_canvas, cells, BOARD_CELL, selected=self.selected)

    def _on_board_click(self, event):
        if self.busy or self._mode() == SENSORLESS:
            return
        c, r = (event.x - PAD) // BOARD_CELL, (event.y - PAD) // BOARD_CELL
        if 0 <= r < 3 and 0 <= c < 3:
            self.selected = r * 3 + c
            self._redraw_initial()

    def _on_partial_key(self, event):
        if event.keysym == "Delete":
            value = None
        elif event.char and event.char in "012345678":
            value = int(event.char)
            if value in self.partial:
                self.partial[self.partial.index(value)] = None
        else:
            return
        self.partial[self.selected] = value
        self._redraw_initial()
        self.reset()

    def _on_key(self, event):
        if self._mode() == PARTIAL:
            if not self.busy and self.selected is not None:
                self._on_partial_key(event)
            return
        if self.busy or self.selected is None or not event.char or event.char not in "012345678":
            return
        value = int(event.char)
        old = self.initial[self.selected]
        if value != old:
            other = self.initial.index(value)
            self.initial[other] = old
            self.initial[self.selected] = value
            self._redraw_initial()
            self.reset()

    def _on_random(self):
        if self.busy:
            return
        self.initial = list(random_state())
        self.selected = None
        self._redraw_initial()
        self.reset()

    def _on_algo_change(self, _event=None):
        algo = self.algo_box.get()
        self.limit_row.pack_forget()
        self.heur_row.pack_forget()
        self.sa_row.pack_forget()
        self.beam_row.pack_forget()
        if algo == "DLS":
            self.limit_row.pack(fill="x", pady=(6, 0), before=self.run_btn)
        elif algo in ("GBFS", "A*", "RBFS", "Hill climbing", "Simulated annealing", "Local beam"):
            self.heur_row.pack(fill="x", pady=(6, 0), before=self.run_btn)
            if algo == "Simulated annealing":
                self.sa_row.pack(fill="x", pady=(6, 0), before=self.run_btn)
            elif algo == "Local beam":
                self.beam_row.pack(fill="x", pady=(6, 0), before=self.run_btn)

        if algo == "Local beam" or algo in CSP_ALGOS:
            self.beam_note.configure(text="Starts from k random states" if algo == "Local beam" else CSP_NOTE)
            self.selected = None
            self._redraw_initial()
            self.initial_label.grid_remove()
            self.initial_canvas.grid_remove()
            self.hint_label.pack_forget()
            self.random_btn.pack_forget()
            self.beam_note.pack(pady=(2, 6))
        else:
            self.beam_note.pack_forget()
            self.initial_label.grid()
            self.initial_canvas.grid()
            if self._mode() == SENSORLESS:
                self.hint_label.pack_forget()
            else:
                self.hint_label.pack(anchor="w", pady=(2, 6))
            if self._mode() == FULL:
                self.random_btn.pack(fill="x")
            else:
                self.random_btn.pack_forget()

        tree_mode = algo == "AND-OR"
        if tree_mode:
            self.path_group.grid_remove()
            self.tree_group.grid()
        else:
            self.tree_group.grid_remove()
            self.path_group.grid()
        for i, rows in enumerate(self.res_rows):
            show = i in ((0, 2, 4) if tree_mode else (0, 2, 3, 5) if algo in CSP_ALGOS else (0, 1, 2, 3))
            for w in rows:
                if show:
                    w.grid()
                else:
                    w.grid_remove()
        self.reset()

    def set_busy(self, busy):
        self.busy = busy
        state = "disabled" if busy else "normal"
        for w in (self.random_btn, self.run_btn, self.step_btn, self.reset_btn):
            w.configure(state=state)
        self.algo_box.configure(state="disabled" if busy else "readonly")
        self.mode_box.configure(state="disabled" if busy else "readonly")
        self.limit_box.configure(state="disabled" if busy else "normal")
        self.heur_box.configure(state="disabled" if busy else "readonly")
        self.t0_box.configure(state="disabled" if busy else "normal")
        self.alpha_box.configure(state="disabled" if busy else "normal")
        self.k_box.configure(state="disabled" if busy else "normal")

    def _start_partial(self, step_mode):
        algo = self.algo_box.get()
        belief = belief_from_pattern(self.partial)
        if not belief:
            self.set_status("No solvable state matches this initial board")
            return
        if not can_reach_single_state(belief):
            self.set_status(f"No solution: {len(belief)} states, some share a blank position and can never merge")
            return
        self.set_busy(True)
        self.set_status(f"{algo} is running...")
        threading.Thread(target=self._partial_worker, args=(belief, step_mode, algo), daemon=True).start()
        self.root.after(50, self._poll_result)

    def _partial_worker(self, belief, step_mode, algo):
        try:
            problem = Problem(belief, belief_is_goal, belief_actions, belief_result, lambda s, a: 1)
            t0 = time.perf_counter()
            result, expanded = PARTIAL_SEARCHERS[algo](problem)
            elapsed = time.perf_counter() - t0
            self._results.put(("partial", result, elapsed, expanded, step_mode, algo))
        except Exception as exc:
            self._results.put(("error", exc))

    def _start_sensorless(self, step_mode):
        self.set_busy(True)
        self.set_status(f"{self.algo_box.get()} is running...")
        threading.Thread(target=self._sensorless_worker, args=(step_mode, self.algo_box.get()), daemon=True).start()
        self.root.after(50, self._poll_result)

    def _sensorless_worker(self, step_mode, algo):
        try:
            belief = belief_from_pattern([None] * 9)
            problem = Problem(belief, belief_is_goal, belief_actions, belief_result, lambda s, a: 1)
            t0 = time.perf_counter()
            result, expanded = PARTIAL_SEARCHERS[algo](problem)
            elapsed = time.perf_counter() - t0
            cards = [(belief_pattern(n.state), len(n.state), len(solution_actions(n))) for n in problem.trace]
            moves = [n.action for n in problem.trace]
            self._results.put(("sensorless", (cards, moves, result), elapsed, expanded, step_mode, algo))
        except Exception as exc:
            self._results.put(("error", exc))

    def _start_search(self, step_mode):
        if self._mode() == PARTIAL:
            return self._start_partial(step_mode)
        if self._mode() == SENSORLESS:
            return self._start_sensorless(step_mode)
        start = tuple(self.initial)
        algo = self.algo_box.get()
        if algo != "Local beam" and algo not in CSP_ALGOS and not is_solvable(start):
            self.set_status("This initial state is unsolvable (wrong parity). Change it or press Random")
            return
        limit = None
        if algo == "DLS":
            try:
                limit = int(self.limit_var.get())
            except ValueError:
                self.set_status("Limit must be an integer >= 0")
                return
            limit = max(0, min(limit, DLS_MAX_LIMIT))
            self.limit_var.set(str(limit))
        sa = None
        if algo == "Simulated annealing":
            try:
                t_0 = float(self.t0_var.get().replace(",", "."))
                alpha = float(self.alpha_var.get().replace(",", "."))
            except ValueError:
                self.set_status("Initial temperature and alpha must be numbers")
                return
            if not (0 < t_0 < math.inf and 0 < alpha < 1):
                self.set_status("Initial temperature must be > 0 and alpha must be in (0, 1)")
                return
            sa = (t_0, alpha)
        k = None
        if algo == "Local beam":
            try:
                k = int(self.k_var.get())
            except ValueError:
                self.set_status("k must be an integer >= 1")
                return
            k = max(1, min(k, BEAM_MAX_K))
            self.k_var.set(str(k))
        self._limit = limit
        self.set_busy(True)
        self.set_status(f"{algo} is running...")
        threading.Thread(target=self._worker, args=(start, step_mode, algo, limit, self.heur_box.get(), sa, k), daemon=True).start()
        self.root.after(50, self._poll_result)

    def _worker(self, start, step_mode, algo, limit=None, heur=None, sa=None, k=None):
        try:
            problem = Problem(start, lambda s: s == GOAL, make_actions, make_result, make_step_cost)
            t0 = time.perf_counter()
            if algo in CSP_ALGOS:
                node = CSP()
                SEARCHERS[algo](node)
                expanded = node.expanded
            elif algo == "DLS":
                node, expanded = dls(problem, limit)
            elif algo == "GBFS":
                node, expanded = gbfs(problem, HEURISTICS[heur])
            elif algo == "A*":
                node, expanded = astar(problem, HEURISTICS[heur])
            elif algo == "RBFS":
                node, expanded = rbfs(problem, HEURISTICS[heur])
            elif algo == "Hill climbing":
                node, expanded = hill_climbing(problem, HEURISTICS[heur])
            elif algo == "Simulated annealing":
                node, expanded = simulated_annealing(problem, HEURISTICS[heur], *sa)
            elif algo == "Local beam":
                node, expanded = local_beam_search(problem, HEURISTICS[heur], k)
            elif algo == "AND-OR":
                problem = Problem(start, lambda s: s == GOAL, make_actions, make_results, make_step_cost)
                node, expanded = and_or_search(problem)
            else:
                node, expanded = SEARCHERS[algo](problem)
            elapsed = time.perf_counter() - t0
            self._results.put(("ok", node, elapsed, expanded, step_mode, algo))
        except Exception as exc:
            self._results.put(("error", exc))

    def _poll_result(self):
        try:
            msg = self._results.get_nowait()
        except queue.Empty:
            self.root.after(50, self._poll_result)
            return
        self.set_busy(False)
        if msg[0] == "error":
            self.set_status(f"Search failed: {msg[1]}")
            return
        _, node, elapsed, expanded, step_mode, algo = msg
        if msg[0] == "sensorless":
            cards, moves, result = node
            self._load_result(cards, moves, 0, algo, elapsed, expanded, step_mode)
            self.cost_var.set("-")
            outcome = "stopped at the node limit" if result == "cutoff" else "no solution"
            self.set_status(f"{algo}: {outcome}. Cards show the expanded nodes in search order (not a path)")
            return
        if msg[0] == "partial":
            if node == "cutoff":
                self.set_status(f"Stopped at the limit of {PARTIAL_MAX_NODES} nodes (not proven unsolvable)")
            elif node == "failure":
                self.set_status("No solution found")
            else:
                states, moves = node
                self._load_result(states, moves, len(states) - 1, algo, elapsed, expanded, step_mode)
            return
        if algo in CSP_ALGOS:
            self._load_csp(node, elapsed, expanded, step_mode, algo)
            return
        if algo == "AND-OR":
            if node == FAILURE:
                self.set_status(f"No plan found within depth {AND_OR_MAX_DEPTH}")
                return
            self._load_plan(node, elapsed, expanded, step_mode)
            return
        if node == "cutoff":
            self.set_status(f"No solution within depth limit {self._limit}. Try a larger limit")
            return
        if node is None:
            if algo == "Local beam":
                self.set_status(f"No goal reached within {BEAM_MAX_ITER} iterations")
            else:
                self.set_status("No solution found")
            return
        states = solution_states(node)
        moves = [None] + solution_actions(node)
        self._load_result(states, moves, node.path_cost, algo, elapsed, expanded, step_mode)
        if algo == "Hill climbing" and node.state != GOAL:
            h = HEURISTICS[self.heur_box.get()](node)
            self.set_status(f"Stuck at local maximum (h = {h})")
        elif algo == "Simulated annealing" and node.state != GOAL:
            h = HEURISTICS[self.heur_box.get()](node)
            self.set_status(f"Cooled down (T = 0) at a non-goal state (h = {h})")
        elif algo == "Local beam":
            self.set_status(f"Path starts from a random state (1 of {self.k_var.get()})")

    def _is_csp(self):
        return self._mode() == FULL and self.algo_box.get() in CSP_ALGOS

    def _load_csp(self, csp, elapsed, expanded, step_mode, algo):
        events = [("start", None, None, (None,) * 9, {}, "")] + csp.events
        patterns = [event[3] for event in events]
        self._load_result(patterns, [None] * len(events), 0, algo, elapsed, expanded,
                          step_mode, events=events)
        self.backtracks_var.set(csp.backtracks)

    def _event_caption(self, i):
        kind, var, value = self.events[i][:3]
        if kind == "start":
            return "Start: assignment = {}"
        if kind == "revise":
            return f"AC-3: arc (X{var}, X{value})"
        if kind == "assign":
            return f"Assign X{var} = {value}"
        return f"Backtrack: remove X{var} = {value}"

    def _rejected_text(self, i):
        rejected, note = self.events[i][4:]
        if not rejected:
            return note
        previous = self.events[i - 1]
        tried = previous[1] + 1 if previous[0] == "assign" else 0 if previous[0] in ("start", "revise") else previous[1]
        lines = [f"✗ {reason}: {', '.join(map(str, values))}" for reason, values in rejected.items()]
        return "\n".join([f"Rejected for X{tried}"] + lines + ([note] if note else []))

    def _draw_event(self, canvas, i, cell):
        draw_board(canvas, self.path_states[i], cell, selected=self.events[i][1])

    def _make_csp_card(self, i):
        solved = None not in self.path_states[i] and self.events[i][0] == "assign"
        border = TREE_GOAL if solved else TRACE_COLORS[self.events[i][0]]
        card = tk.Frame(self.path_inner, bg="white", width=self.card_w, height=TRACE_H,
                        highlightthickness=2, highlightbackground=border)
        card.pack_propagate(False)
        card.border = border
        px = board_px(CARD_CELL)
        cv = tk.Canvas(card, width=px, height=px, bg="white", highlightthickness=0)
        cv.pack(pady=(6, 2))
        self._draw_event(cv, i, CARD_CELL)
        lbl = tk.Label(card, text=self._event_caption(i), bg="white", font=("Helvetica", 8, "bold"))
        lbl.pack()
        info = tk.Label(card, text=self._rejected_text(i), bg="white", fg="#6b7280", font=("Helvetica", 8),
                        wraplength=TRACE_W - 12)
        info.pack()
        for w in (card, cv, lbl, info):
            w.bind("<Button-1>", lambda e, i=i: self._jump(i))
        return card

    def _ms(self):
        return int(self.speed.get())

    def _on_run(self):
        if self.algo_box.get() == "AND-OR":
            return self._run_plan()
        if self.playing:
            return self._pause()
        if not self.path_states:
            return self._start_search(step_mode=False)
        if self.pos >= len(self.path_states) - 1:
            self._jump(0)
        self._play()

    def _on_step(self):
        if self.algo_box.get() == "AND-OR":
            return self._expand_level()
        self._step(+1)

    def _play(self):
        self.playing = True
        self.run_btn.configure(text="Pause")
        self._tick()

    def _tick(self):
        if not self.playing:
            return
        if self.pos >= len(self.path_states) - 1:
            return self._pause()
        self._step(+1)
        self._job = self.root.after(self._ms() + 120, self._tick)

    def _pause(self):
        self.playing = False
        if self._job:
            self.root.after_cancel(self._job)
            self._job = None
        self.run_btn.configure(text="Run")

    def _step(self, d):
        if self.board.busy or self.busy:
            return
        if not self.path_states:
            return self._start_search(step_mode=True)
        nxt = self.pos + d
        if 0 <= nxt < len(self.path_states):
            self.pos = nxt
            if self._mode() == FULL and not self._is_csp():
                self.board.slide(self.path_states[nxt], self._ms())
            self._show_upto(nxt, focus=True)

    def _skip(self):
        self._jump(len(self.path_states) - 1)

    def _update_skip(self):
        show = SKIP_FROM <= self.pos < len(self.path_states) - 1
        if show and not self.skip_btn.winfo_ismapped():
            self.skip_btn.pack(side="left", padx=(14, 0))
        elif not show and self.skip_btn.winfo_ismapped():
            self.skip_btn.pack_forget()

    def _jump(self, i):
        self._pause()
        self.pos = i
        if self._mode() == FULL and not self._is_csp():
            self.board.set_state(self.path_states[i])
        self._show_upto(i, focus=True)

    def reset(self):
        self._pause()
        self.pos = 0
        if self._is_csp():
            self.board.set_state((0,) * 9)
            draw_board(self.board.cv, (None,) * 9, self.board.cell)
        elif self._mode() == FULL:
            self.board.set_state((0,) * 9 if self.algo_box.get() == "Local beam" else tuple(self.initial))
        else:
            self.board.set_state((0,) * 9)
            draw_board(self.board.cv, self._pattern(), self.board.cell)
        self._set_card_width(CARD_W)
        self.move_var.set("")
        self.skip_btn.pack_forget()
        for card in self.cards.values():
            card.destroy()
        self.cards, self.path_states, self.path_moves = {}, [], []
        self.shown, self.current, self.page, self._lo = 0, None, 0, 0
        self._update_pager()
        for var in (self.time_var, self.cost_var, self.nodes_var, self.step_var, self.plan_var, self.backtracks_var):
            var.set("-")
        self.plan_root, self.levels, self.events = None, 0, []
        self._draw_tree()
        self.empty_label.grid(row=0, column=0, padx=6, pady=6, sticky="nw")
        self.path_canvas.yview_moveto(0)
        self.set_status("")

    def set_status(self, text):
        self.status_var.set(text)

    def _load_result(self, path_states, path_moves, path_cost, algo, elapsed, nodes_expanded, step_mode, events=()):
        self.reset()
        self.events = list(events)
        self.path_cost = path_cost
        self.algo_name = algo
        self.path_states, self.path_moves = list(path_states), list(path_moves)
        cost = len(self.path_states) - 1
        self.time_var.set(f"{elapsed * 1000:.2f} ms")
        self.cost_var.set(str(self.path_cost if self.algo_name in ("UCS", "A*", "RBFS") else cost))
        self.nodes_var.set(nodes_expanded)
        self.pos = 0
        if self._is_csp():
            self._set_card_width(TRACE_W)
        elif self._mode() == FULL:
            self.board.set_state(self.path_states[0])
        elif self._mode() == SENSORLESS:
            self._set_card_width(170)
        else:
            most = max(len(b) for b in self.path_states)
            self._set_card_width(max(150, most * (board_px(CARD_CELL) + 8) + 12))
        self._show_upto(0, focus=True)
        if step_mode:
            self._step(+1)
        else:
            self._play()

    def _show_upto(self, k, focus):
        self._update_skip()
        self.empty_label.grid_forget()
        self.shown = max(self.shown, k + 1)
        self._render_page(k // PAGE_SIZE if focus else self._last_page())
        total = len(self.path_states) - 1
        if focus:
            if self._mode() == SENSORLESS:
                draw_board(self.board.cv, self.path_states[k][0], self.board.cell)
            self._set_current(k)
            self.step_var.set(f"{k} / {total}")
            if self._is_csp():
                self._draw_event(self.board.cv, k, self.board.cell)
                text = self._rejected_text(k).replace("\n", "   ")
                self.move_var.set(self._event_caption(k) + ("\n" + text if text else ""))
            else:
                self.move_var.set("Start" if k == 0 else f"{MOVE_LABEL[self.path_moves[k]]}")
            self._scroll_to(k)
        else:
            self._set_current(None)
            self.step_var.set(f"{total} / {total}")

    def _set_card_width(self, width):
        if width != self.card_w:
            self.card_w = width
            self._relayout(self.path_canvas.winfo_width())

    def _make_belief_card(self, i):
        belief = self.path_states[i]
        border = TREE_GOAL if belief_is_goal(belief) else CARD_BORDER
        card = tk.Frame(self.path_inner, bg="white", width=self.card_w, height=CARD_H,
                        highlightthickness=2, highlightbackground=border)
        card.pack_propagate(False)
        card.border = border
        row = tk.Frame(card, bg="white")
        row.pack(pady=(6, 2))
        boards = []
        px = board_px(CARD_CELL)
        for state in sorted(belief):
            blocked = i > 0 and state in self.path_states[i - 1] and self.path_moves[i] not in make_actions(state)
            cv = tk.Canvas(row, width=px, height=px, bg="white", highlightthickness=2,
                           highlightbackground=BLOCKED_BORDER if blocked else "white")
            cv.pack(side="left", padx=2)
            draw_board(cv, state, CARD_CELL)
            boards.append(cv)
        caption = "Start" if i == 0 else f"{i}. {MOVE_LABEL[self.path_moves[i]]}"
        count = f"{len(belief)} state" + ("s" if len(belief) > 1 else "")
        lbl = tk.Label(card, text=f"{caption} ({count})", bg="white", font=("Helvetica", 9))
        lbl.pack()
        for w in (card, row, lbl, *boards):
            w.bind("<Button-1>", lambda e, i=i: self._jump(i))
        return card

    def _make_sensorless_card(self, i):
        pattern, size, depth = self.path_states[i]
        card = tk.Frame(self.path_inner, bg="white", width=self.card_w, height=CARD_H,
                        highlightthickness=2, highlightbackground=CARD_BORDER)
        card.pack_propagate(False)
        px = board_px(CARD_CELL)
        cv = tk.Canvas(card, width=px, height=px, bg="white", highlightthickness=0)
        cv.pack(pady=(6, 2))
        draw_board(cv, pattern, CARD_CELL)
        caption = "Start" if i == 0 else f"Node {i}: {MOVE_LABEL[self.path_moves[i]]}"
        lbl = tk.Label(card, text=f"{caption}\ndepth {depth} ({size} states)", bg="white", font=("Helvetica", 8))
        lbl.pack()
        for w in (card, cv, lbl):
            w.bind("<Button-1>", lambda e, i=i: self._jump(i))
        return card

    def _make_card(self, i):
        if self._mode() == SENSORLESS:
            return self._make_sensorless_card(i)
        if self._mode() == PARTIAL:
            return self._make_belief_card(i)
        if self._is_csp():
            return self._make_csp_card(i)
        card = tk.Frame(self.path_inner, bg="white", width=CARD_W, height=CARD_H,
                        highlightthickness=2, highlightbackground=CARD_BORDER)
        card.pack_propagate(False)
        px = board_px(CARD_CELL)
        cv = tk.Canvas(card, width=px, height=px, bg="white", highlightthickness=0)
        cv.pack(pady=(6, 2))
        draw_board(cv, self.path_states[i], CARD_CELL)
        caption = "Start" if i == 0 else f"{i}. {MOVE_LABEL[self.path_moves[i]]}"
        lbl = tk.Label(card, text=caption, bg="white", font=("Helvetica", 9))
        lbl.pack()
        for w in (card, cv, lbl):
            w.bind("<Button-1>", lambda e, i=i: self._jump(i))
        return card

    def _place_card(self, i):
        n = i - self._lo
        self.cards[i].grid(row=n // self._cols, column=n % self._cols, padx=GAP, pady=GAP)

    def _set_current(self, k):
        old = self.cards.get(self.current)
        if old is not None:
            old.configure(highlightbackground=getattr(old, "border", CARD_BORDER))
        self.current = k
        if k in self.cards:
            self.cards[k].configure(highlightbackground=CARD_CURRENT)

    def _last_page(self):
        return (self.shown - 1) // PAGE_SIZE if self.shown else 0

    def _page_bounds(self, page):
        lo = page * PAGE_SIZE
        return lo, min(self.shown, lo + PAGE_SIZE)

    def _render_page(self, page):
        page = max(0, min(page, self._last_page()))
        if page != self.page:
            for card in self.cards.values():
                card.destroy()
            self.cards = {}
            self.path_canvas.yview_moveto(0)
        self.page = page
        lo, hi = self._page_bounds(page)
        self._lo = lo
        for i in range(lo, hi):
            if i not in self.cards:
                self.cards[i] = self._make_card(i)
                self._place_card(i)
        if self.current in self.cards:
            self.cards[self.current].configure(highlightbackground=CARD_CURRENT)
        self._update_pager()

    def _goto_page(self, page):
        if self.shown:
            self._render_page(page)

    def _update_pager(self):
        if self.shown > PAGE_SIZE:
            lo, hi = self._page_bounds(self.page)
            self.page_var.set(f"Page {self.page + 1} / {self._last_page() + 1}   (steps {lo}-{hi - 1})")
            self.pager.grid()
        else:
            self.pager.grid_remove()

    def _scroll_to(self, k):
        self.root.update_idletasks()
        total_h = self.path_inner.winfo_height()
        if total_h <= 0:
            return
        top, bottom = self.path_canvas.yview()
        card = self.cards[k]
        card_top = (card.winfo_y() - GAP) / total_h
        card_bottom = (card.winfo_y() + card.winfo_height() + GAP) / total_h
        if card_bottom > bottom:
            self.path_canvas.yview_moveto(card_bottom - (bottom - top))
        elif card_top < top:
            self.path_canvas.yview_moveto(card_top)

    def _on_path_resize(self, event):
        self.path_canvas.itemconfigure(self.inner_id, width=event.width)
        self._relayout(event.width)

    def _relayout(self, width):
        cols = max(1, width // (self.card_w + 2 * GAP))
        if cols != self._cols:
            for c in range(max(cols, self._cols) + 1):
                self.path_inner.columnconfigure(c, weight=1 if c < cols else 0)
            self._cols = cols
            for i in list(self.cards):
                self._place_card(i)

    def _on_wheel(self, event):
        try:
            widget = self.root.winfo_containing(event.x_root, event.y_root)
        except KeyError:
            return
        if widget is None:
            return
        if str(widget).startswith(str(self.path_group)):
            canvas = self.path_canvas
        elif str(widget).startswith(str(self.tree_group)):
            canvas = self.tree_canvas
        else:
            return
        if event.num == 4:
            delta = -1
        elif event.num == 5:
            delta = 1
        elif sys.platform == "darwin":
            delta = -event.delta
        else:
            delta = -int(event.delta / 120)
        canvas.yview_scroll(delta, "units")

if __name__ == "__main__":
    app_root = tk.Tk()
    PuzzleApp(app_root)
    app_root.mainloop()