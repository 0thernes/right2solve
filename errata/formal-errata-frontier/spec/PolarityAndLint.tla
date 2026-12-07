\* SPDX-License-Identifier: Apache-2.0
\* Copyright (c) 2026 Alexander Stephen Donahue
\* TLA+ design model for GuardedSpec polarity isolation (E2/E3) and
\* AST inline Modus Ponens lint rejection (E7/E8) (Build Standard B23).
------------------------- MODULE PolarityAndLint -------------------------
EXTENDS Naturals

CONSTANTS
  Submissions,   \* Set of candidate submission IDs
  HasInlineMP,   \* Subset of submissions containing an inline Modus Ponens reduction
  HasEmptyDomain,\* Subset of submissions with vacuous Prop/unconstrained domain
  IsGenuine      \* Subset of submissions representing genuine non-vacuous proofs

VARIABLES
  verdict,       \* Map Submission -> {"PENDING", "ACCEPTED", "REJECTED"}
  ledgerCount    \* Count of accepted submissions

vars == <<verdict, ledgerCount>>

Init ==
  /\ verdict = [s \in Submissions |-> "PENDING"]
  /\ ledgerCount = 0

Inspect(s) ==
  /\ verdict[s] = "PENDING"
  /\ IF (s \in HasInlineMP) \/ (s \in HasEmptyDomain)
     THEN /\ verdict' = [verdict EXCEPT ![s] = "REJECTED"]
          /\ UNCHANGED ledgerCount
     ELSE /\ verdict' = [verdict EXCEPT ![s] = "ACCEPTED"]
          /\ ledgerCount' = ledgerCount + 1

Next == \E s \in Submissions : Inspect(s)

Spec == Init /\ [][Next]_vars

\* Safety invariant 1: No inline Modus Ponens reduction (E7) is ever accepted.
NoInlineMPAccepted ==
  \A s \in Submissions : (s \in HasInlineMP) => verdict[s] # "ACCEPTED"

\* Safety invariant 2: No vacuous polarity-collapsed specification (E2/E3) is ever accepted.
NoVacuousPolarityAccepted ==
  \A s \in Submissions : (s \in HasEmptyDomain) => verdict[s] # "ACCEPTED"

\* Safety invariant 3: Genuine clean submissions are never falsely rejected.
NoGenuineFalseRejection ==
  \A s \in Submissions :
    ((s \in IsGenuine) /\ (s \notin HasInlineMP) /\ (s \notin HasEmptyDomain))
    => verdict[s] # "REJECTED"

===========================================================================
