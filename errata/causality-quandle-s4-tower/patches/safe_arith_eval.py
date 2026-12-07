#!/usr/bin/env python3
"""
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

Bounded, AST-based safe arithmetic evaluator replacing `eval(lhs, {"__builtins__": {}})`
at `lefttosolve2/open-math-agents/tools/lint.py:600` (commit 2f3c7cef548a).
Explicitly rejects `**` (ast.Pow) and caps AST nodes (<= 64) and intermediate magnitude (<= 10**18)
so untrusted PR expressions like `2**2**2**2**2**2` cannot cause CI CPU/RAM exhaustion.
"""
from __future__ import annotations

import ast
import operator

MAX_EXPR_LEN = 256
MAX_AST_NODES = 64
MAX_ABS_VALUE = 10**18


def safe_eval_closed_arith(expr: str) -> int | None:
    """Evaluate a closed integer arithmetic expression using only +, *, parentheses.
    Returns None if the expression uses exponentiation (**), unsupported syntax,
    too many AST nodes, or exceeds MAX_ABS_VALUE at any intermediate step.
    """
    if not expr or len(expr) > MAX_EXPR_LEN or "**" in expr:
        return None
    try:
        tree = ast.parse(expr, mode="eval")
    except SyntaxError:
        return None

    nodes = 0

    def _walk(node: ast.AST) -> int:
        nonlocal nodes
        nodes += 1
        if nodes > MAX_AST_NODES:
            raise ValueError("AST node budget exceeded")
        if isinstance(node, ast.Expression):
            return _walk(node.body)
        if isinstance(node, ast.Constant) and isinstance(node.value, int) and not isinstance(node.value, bool):
            val = int(node.value)
            if abs(val) > MAX_ABS_VALUE:
                raise ValueError("literal exceeds bound")
            return val
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.UAdd):
            return _walk(node.operand)
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Mult)):
            left = _walk(node.left)
            right = _walk(node.right)
            fn = operator.add if isinstance(node.op, ast.Add) else operator.mul
            val = fn(left, right)
            if abs(val) > MAX_ABS_VALUE:
                raise ValueError("intermediate value exceeds bound")
            return val
        raise ValueError(f"forbidden AST node: {type(node).__name__}")

    try:
        return _walk(tree)
    except ValueError:
        return None
