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

namespace EN.Certificate.ReplayDegreeRows.Rows17728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 8157, 4, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (8157 : ActiveMask 4) ReplayCompact.Counts6.actions149 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (8157 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions149 ReplayCompact.Counts6.actionsOK149 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (48061 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (48061 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (48124 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (48124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 49085, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (49085 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (49085 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (49086 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (49086 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (65469 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (65469 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 112123, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (112123 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (112123 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (114169 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (114169 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (122747 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (122747 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (131005 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (131005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376057, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (376057 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (376057 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 380795, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (380795 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (380795 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (380798 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (380798 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (384957 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (384957 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (384958 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (384958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (393149 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (393149 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (425917 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (425917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (454525 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (454525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (458685 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (458685 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (522111 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (522111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 8157, 4, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 11, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 8157, 4, 11, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 48061, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 48061, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 49085, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 49086, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 65469, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 65469, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 112123, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 112123, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 376057, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 376057, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 380795, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-300767) 16777216, #[(⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove58), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-300767) 16777216, #[(⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1155285) 67108864, #[(⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48124, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove17), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1034375) 67108864, #[(⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove72), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove34), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove36), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove38), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def row4 : WeightedRow := ⟨mkRat (-1034375) 67108864, #[(⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  rowOK3 H w D hD

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-469765) 33554432, #[(⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 384958, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458685, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove50), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove17), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove23), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove54), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove29), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-566613) 67108864, #[(⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-769849) 67108864, #[(⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove75), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove76), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove71), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-757407) 67108864, #[(⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove66), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-566613) 67108864, #[(⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48061, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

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
  replayPatternAt 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-769849) 67108864, #[(⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49085, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove75), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove76), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove71), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-757407) 67108864, #[(⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48124, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49086, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 65469, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove74), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove66), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove27), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-265541) 67108864, #[(⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 11, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove59), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove61), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove51), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove55), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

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
  replayPatternAt 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-549839) 67108864, #[(⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 11, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 48061, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove75), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove60), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove36), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove71), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove62), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove52), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove56), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove57), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-461433) 67108864, #[(⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 11, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48124, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 9, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376057, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove1), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove2), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove3), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove4), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove9), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove10), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove11), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove12), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove17), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove18), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove19), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove20), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove25), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove26), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove78), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove28), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨8157, (0, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-381843) 67108864, #[(⟨6, 8157, 4, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 8157, 4, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48061, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 13, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49085, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122747, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384957, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 10, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49086, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384958, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 65469, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131005, 12, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 393149, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 13, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522111, 10, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove33), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove34), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove35), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove36), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove37), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove5), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove6), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove7), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove8), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove38), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove39), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove40), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove41), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove13), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove14), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove15), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove16), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove42), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove43), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove44), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove45), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove21), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove22), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove67), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove24), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove46), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove47), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove48), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove49), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove68), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove30), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove69), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17664.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask08157.vertex3 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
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

end EN.Certificate.ReplayDegreeRows.Rows17728
