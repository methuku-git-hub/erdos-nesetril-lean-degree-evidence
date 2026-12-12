module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17664
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows17696

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (48061 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (48061 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (48124 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (48124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 112123, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (112123 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (112123 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 114169, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (114169 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (114169 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 122747, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (376057 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (376057 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (380795 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (380795 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (380798 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (380798 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 384957, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (384957 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (384957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (384958 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (384958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (393149 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (393149 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (425917 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (425917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (454525 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (454525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (458685 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (458685 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (522111 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (522111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨7, 48061, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨7, 48061, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 49086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 49086, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 49086, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 112123, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 112123, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 112123, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 112123, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 112123, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 114169, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 114169, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 114169, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 122747, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 122747, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 122747, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 122747, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 122747, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 122747, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 122747, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 122747, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 122747, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[10]? = some ⟨7, 122747, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[11]? = some ⟨7, 122747, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 122750, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 122750, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 122750, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 122750, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 122750, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[11]? = some ⟨7, 122750, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[12]? = some ⟨7, 122750, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[13]? = some ⟨7, 122750, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[14]? = some ⟨7, 122750, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[15]? = some ⟨7, 122750, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[16]? = some ⟨7, 122750, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[17]? = some ⟨7, 122750, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[18]? = some ⟨7, 122750, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[19]? = some ⟨7, 122750, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[20]? = some ⟨7, 122750, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[21]? = some ⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 131005, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 131005, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 131005, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[11]? = some ⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 380795, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 380795, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 380795, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 380798, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 380798, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 380798, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 380798, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 380798, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 380798, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 380798, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 384957, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[3]? = some ⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 384958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 384958, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 384958, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 384958, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[8]? = some ⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[9]? = some ⟨7, 384958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[10]? = some ⟨7, 384958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[11]? = some ⟨7, 384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 393149, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[6]? = some ⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 425917, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 454525, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 454525, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 454525, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[6]? = some ⟨7, 454525, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[7]? = some ⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[8]? = some ⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[9]? = some ⟨7, 454525, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[10]? = some ⟨7, 454525, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[11]? = some ⟨7, 454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 458685, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 458685, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 458685, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[9]? = some ⟨7, 458685, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[10]? = some ⟨7, 458685, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[11]? = some ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-872999) 67108864, #[(⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove33), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove34), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove76), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove38), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1308635) 67108864, #[(⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 4, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove50), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove66), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove54), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1056565) 67108864, #[(⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1259045) 67108864, #[(⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 4, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove75), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove76), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove71), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-471973) 33554432, #[(⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48124, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove17), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-935643) 67108864, #[(⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 4, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48061, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove34), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove76), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove38), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-437197) 33554432, #[(⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove70), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove71), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove38), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove54), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-556969) 33554432, #[(⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove50), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove17), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove54), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (644053) 67108864, #[(⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove79), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove80), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove81), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove82), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove83), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (644053) 67108864, #[(⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove79), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove80), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove81), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove82), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove83), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-8715979) 67108864, #[(⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove84), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove85), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove81), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove86), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove66), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove87), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove88), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove83), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove89), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (644053) 67108864, #[(⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove79), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove80), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove81), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove82), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove83), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (644053) 67108864, #[(⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 49085, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove79), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove80), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove81), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove82), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove83), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-8715979) 67108864, #[(⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425917, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 65469, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove84), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove85), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove81), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove86), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove66), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove87), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove88), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove83), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove89), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-455565) 67108864, #[(⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove90), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove64), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove82), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove65), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 3), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-352717) 33554432, #[(⟨6, 8157, 2, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 2, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove75), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove76), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove71), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove90), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove63), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove82), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove65), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove31), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 1 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

theorem verifiedRows {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ∀ row ∈ rows, evaluate (rowTable row.terms) (fun K => tK K H w D) = 0 := by
  intro row hr
  simp only [rows, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact rowOK0 H w D hD
  · exact rowOK1 H w D hD
  · exact rowOK2 H w D hD
  · exact rowOK3 H w D hD
  · exact rowOK4 H w D hD
  · exact rowOK5 H w D hD
  · exact rowOK6 H w D hD
  · exact rowOK7 H w D hD
  · exact rowOK8 H w D hD
  · exact rowOK9 H w D hD
  · exact rowOK10 H w D hD
  · exact rowOK11 H w D hD
  · exact rowOK12 H w D hD
  · exact rowOK13 H w D hD
  · exact rowOK14 H w D hD
  · exact rowOK15 H w D hD

theorem terms_zero {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    ((rows.map degreeReplayTerms).map fun (q, l) =>
      (q : ℝ) * evaluate (replayTermsTable l) (fun K => tK K H w D)).sum = 0 :=
  degreeReplayTerms_zero H w D rows (verifiedRows H w D hD)

end EN.Certificate.ReplayDegreeRows.Rows17696
