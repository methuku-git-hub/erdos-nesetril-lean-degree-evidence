module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15360
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows15488

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5951, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5951, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39551, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39923, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 40575, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (40575 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (40575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (41967 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (41967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (42495 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (42495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48113, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 48703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 48831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (59327 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (59327 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 113983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 114039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 114047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114169, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114169 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114169 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 114495, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (120571 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (120571 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 375911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 375919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 375935, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 376059, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 376063, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (376063 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (376063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (378111 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (378111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (378359 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (378359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (378367 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (378367 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 380279, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (380279 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (380279 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (380287 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (380287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (380411 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (380411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (380415 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (380415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (380731 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (380731 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (380735 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (380735 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (380797 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (380797 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 380798, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (380798 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (380798 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 380799, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (380863 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (380863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 380927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5951, 1, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5951, 1, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5951, 1, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5951, 1, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 5951, 1, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[14]? = some ⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39551, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39923, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39923, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 40575, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 42495, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44013, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44013, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48113, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48113, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48629, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 48703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 48703, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 48766, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 48831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 48831, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 48831, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 59327, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 59327, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 113983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 113983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 114038, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 114039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 114047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114169, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 114169, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 114495, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 120447, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 120447, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 120447, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 120571, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[4]? = some ⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 375911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 375911, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 375919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 375919, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 375935, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 375935, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 375935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 376059, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 376063, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 378111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 378111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 378359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 378359, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 378367, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 378367, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 380279, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 380279, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 380279, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 380279, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[4]? = some ⟨7, 380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 380287, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 380287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 380411, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 380415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 380415, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 380731, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 380731, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 380735, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 380735, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 380797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 380798, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 380798, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 380799, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[3]? = some ⟨7, 380799, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 380863, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target194 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target195 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target196 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[3]? = some ⟨7, 380926, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target197 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 380927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target198 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target199 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target200 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-568129) 67108864, #[(⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove145), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove146), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove93), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove123), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove138), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove147), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove101), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove127), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove140), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove148), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove149), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-158157) 16777216, #[(⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48113, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120571, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380731, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove150), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove105), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove129), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove141), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove162), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove148), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove151), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove155), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove133), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove143), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove149), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target197, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 5 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-313407) 33554432, #[(⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove89), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove90), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove91), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove93), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove97), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove98), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove99), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove101), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove105), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove155), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-786473) 33554432, #[(⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove121), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove90), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove164), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove123), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove125), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove98), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove126), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove127), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove129), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove162), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-309127) 33554432, #[(⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove137), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove91), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove164), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove138), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove99), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove126), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove140), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove141), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove162), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove143), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-3965) 1048576, #[(⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove145), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove146), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove93), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove123), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove138), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove147), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove101), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove127), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove140), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove148), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove149), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-3965) 1048576, #[(⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-533203) 67108864, #[(⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48113, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120571, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380731, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove150), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove105), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove129), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove141), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove162), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove148), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove151), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove155), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove133), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove143), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove149), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target194, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target198, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-795669) 67108864, #[(⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove89), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove90), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove91), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove93), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove97), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove98), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove99), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove101), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove105), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove155), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-725299) 67108864, #[(⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove121), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove90), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove164), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove123), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove125), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove98), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove126), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove127), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove129), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove162), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove133), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-318015) 33554432, #[(⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 41967, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove137), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove91), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove164), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove138), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove139), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove99), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove126), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove140), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove141), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove162), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove143), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-140897) 16777216, #[(⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44013, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove146), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove93), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove123), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove138), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove147), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove101), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove127), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove140), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove148), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove149), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-896001) 67108864, #[(⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove161), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove97), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove125), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove98), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove139), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove99), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove126), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove147), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove101), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove127), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove140), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove151), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove155), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove133), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove143), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove149), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-573737) 33554432, #[(⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48113, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 11, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 0, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove150), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove105), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove129), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove141), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove162), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove148), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove142), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove151), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove155), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove133), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove143), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove149), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove144), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target195, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target199, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1089175) 67108864, #[(⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove89), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove90), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove91), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove93), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove95), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove97), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove98), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove99), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove101), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove103), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove105), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove107), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove152), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove111), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove155), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove115), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove158), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove159), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5951, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-734431) 67108864, #[(⟨6, 5951, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove88), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove121), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove90), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove122), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove92), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove123), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove94), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove124), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove96), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove125), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove98), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove126), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove100), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove127), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove102), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove128), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove104), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove129), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove163), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove130), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove108), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove131), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove153), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove132), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove154), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove133), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove156), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove134), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove157), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove135), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove118), (target196, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove136), (target200, EN.Certificate.ReplayDegreeMaskMoves.Rows15360.maskMove120)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows15488
