---- MODULE HomogeneousKaprekar ----
\* SPDX-License-Identifier: Apache-2.0
\* Copyright (c) 2026 Alexander Stephen Donahue
\*
\* TLA+ Design Model Checking Specification (`B23`) of the 5D Homogeneous
\* Kaprekar Operator Phi on N^5 (corresponding to Lean 4 module
\* `lean/LtsFrontier/KaprekarHomogeneous.lean` and C++20 oracle).
\* Verifies safety invariants: MassConserved, LyapunovU, and SecondLyapunovOnCone.

EXTENDS Naturals

CONSTANTS MaxCoord

VARIABLES v1, v2, v3, v4, u, initMass

Min2(a, b) == IF a <= b THEN a ELSE b
Max2(a, b) == IF a >= b THEN a ELSE b
Min3(a, b, c) == Min2(a, Min2(b, c))

Mass == v1 + v2 + v3 + v4 + u

U1 == 2 * u
U2 == U1 + v1
U3 == U2 + v2
U4 == U3 + v3
U5 == U4 + v4
U6 == U5 + v4
U7 == U6 + v3
U8 == U7 + v2

L2 == v1
L3 == L2 + v2
L4 == L3 + v3
L5 == L4 + v4
L6 == L5 + v4
L7 == L6 + v3
L8 == L7 + v2
L9 == L8 + v1

Q8 == Min3(Mass, U1, L2)
Q7 == Max2(Min3(Mass, U2, L2), Min3(Mass, U1, L3))
Q6 == Max2(Max2(Min3(Mass, U3, L2), Min3(Mass, U2, L3)), Min3(Mass, U1, L4))
Q5 == Max2(Max2(Min3(Mass, U4, L2), Min3(Mass, U3, L3)),
           Max2(Min3(Mass, U2, L4), Min3(Mass, U1, L5)))
Q4 == Max2(Max2(Max2(Min3(Mass, U5, L2), Min3(Mass, U4, L3)), Min3(Mass, U3, L4)),
           Max2(Min3(Mass, U2, L5), Min3(Mass, U1, L6)))
Q3 == Max2(Max2(Max2(Min3(Mass, U6, L2), Min3(Mass, U5, L3)), Min3(Mass, U4, L4)),
           Max2(Max2(Min3(Mass, U3, L5), Min3(Mass, U2, L6)), Min3(Mass, U1, L7)))
Q2 == Max2(Max2(Max2(Min3(Mass, U7, L2), Min3(Mass, U6, L3)),
                Max2(Min3(Mass, U5, L4), Min3(Mass, U4, L5))),
           Max2(Max2(Min3(Mass, U3, L6), Min3(Mass, U2, L7)), Min3(Mass, U1, L8)))
Q1 == Max2(Max2(Max2(Min3(Mass, U8, L2), Min3(Mass, U7, L3)),
                Max2(Min3(Mass, U6, L4), Min3(Mass, U5, L5))),
           Max2(Max2(Min3(Mass, U4, L6), Min3(Mass, U3, L7)),
                Max2(Min3(Mass, U2, L8), Min3(Mass, U1, L9))))

Init ==
  /\ v1 \in 0..MaxCoord
  /\ v2 \in 0..MaxCoord
  /\ v3 \in 0..MaxCoord
  /\ v4 \in 0..MaxCoord
  /\ u  \in 0..MaxCoord
  /\ initMass = v1 + v2 + v3 + v4 + u

Next ==
  /\ v1' = (Q1 - Q2) + Q8
  /\ v2' = (Q2 - Q3) + (Q7 - Q8)
  /\ v3' = (Q3 - Q4) + (Q6 - Q7)
  /\ v4' = (Q4 - Q5) + (Q5 - Q6)
  /\ u'  = Mass - Q1
  /\ UNCHANGED initMass

TypeOK ==
  /\ v1 \in Nat /\ v2 \in Nat /\ v3 \in Nat /\ v4 \in Nat /\ u \in Nat

MassConserved == (v1 + v2 + v3 + v4 + u) = initMass

LyapunovStep == [][u' <= u]_<<v1, v2, v3, v4, u, initMass>>

SecondLyapunovOnCone ==
  [][(2 * u <= v4) => (Min2(v1', 2 * u') >= Min2(v1, 2 * u))]_<<v1, v2, v3, v4, u, initMass>>

Spec == Init /\ [][Next]_<<v1, v2, v3, v4, u, initMass>>

====
