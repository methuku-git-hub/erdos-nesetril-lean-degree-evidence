module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayDegreeMaskMoves.Rows15552
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows15600

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (5951 : ActiveMask 4) ReplayCompact.Counts6.actions133 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (5951 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions133 ReplayCompact.Counts6.actionsOK133 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 39551, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (39551 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (39551 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (39923 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (39923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (40575 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (40575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (41967 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (41967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (42495 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (42495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (44013 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (44013 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48113 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48627 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48627 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48629 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48629 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (48703 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (48703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (48766 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (48766 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (59135 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (59135 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (59327 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (59327 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 113967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (113967 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (113967 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 113983, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (113983 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (113983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114169 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114169 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (114495 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (114495 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 120571, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (120571 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (120571 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 120703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 375911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375911, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (375911 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (375911 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (375919 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (375919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (376059 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (376059 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (376063 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (376063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378111, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (378111 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (378111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 378359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378359, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (378359 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (378359 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (378367 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (378367 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 380279, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (380279 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (380279 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 380287, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (380287 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (380287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 380411, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (380411 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (380411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 380415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (380415 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (380415 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 380731, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380731, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (380731 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (380731 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (380735 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (380735 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (380797 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (380797 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (380798 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (380798 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (380863 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (380863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 5951, 5, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 39551, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 48766, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 113967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 113983, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 120447, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 120571, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 120571, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 120703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 120703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[3]? = some ⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 375911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 375911, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 375911, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 378111, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 378111, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 378359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 378359, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 378359, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 378359, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 380279, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 380279, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 380287, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 380287, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 380411, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 380411, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 380415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 380415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 380731, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 380731, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 380731, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 380731, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-201331) 33554432, #[(⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove2), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove72), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove4), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove5), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove9), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove10), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove11), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove13), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove17), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove25), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove67), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1119067) 67108864, #[(⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44013, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove33), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove34), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove35), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove36), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove5), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove37), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove38), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove39), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove13), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove41), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove64), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove70), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove45), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-843789) 67108864, #[(⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove49), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove50), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove51), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove52), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove9), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove10), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove11), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove37), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove38), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove39), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove13), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove53), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove65), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove55), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove71), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove25), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove67), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove45), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1023537) 67108864, #[(⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48113, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 11, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove57), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove58), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove59), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove60), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove17), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove41), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove64), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove70), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove53), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove65), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove55), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove71), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove25), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove67), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove45), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-99171) 8388608, #[(⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove61), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove62), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove2), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove4), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove34), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove36), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove50), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove52), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove10), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove38), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove58), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove60), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove64), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove70), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove65), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove71), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove67), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-515571) 33554432, #[(⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove68), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove62), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove72), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove4), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove35), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove36), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove51), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove52), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove11), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove39), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove59), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove60), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove70), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove55), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove71), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove67), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-188561) 33554432, #[(⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 41967, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove1), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove2), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove72), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove4), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove5), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove9), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove10), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove11), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove13), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove17), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove25), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove67), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-499329) 67108864, #[(⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove69), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove33), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove34), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove35), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove36), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove5), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove37), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove38), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove39), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove13), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove41), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove64), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove70), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove45), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-499329) 67108864, #[(⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 6, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-538147) 67108864, #[(⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 5, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48113, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 2, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120571, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380731, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 5, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove57), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove58), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove59), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove60), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove17), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove41), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove64), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove70), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove24), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove53), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove65), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove55), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove71), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove25), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove67), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove45), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-2111085) 67108864, #[(⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39551, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove61), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove62), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove2), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove4), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove34), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove36), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove50), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove52), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove10), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove38), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove58), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove63), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove42), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove74), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove75), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove54), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove56), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove28), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1974107) 67108864, #[(⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 39923, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40575, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove68), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove62), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove72), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove4), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove35), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove36), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove51), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove52), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove11), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove39), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove59), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove63), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove74), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove75), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove55), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove56), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove28), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-936247) 33554432, #[(⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 8, 8, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 41967, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42495, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48627, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove1), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove2), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove72), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove4), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove5), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove9), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove10), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove11), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove12), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove13), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove17), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove75), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove25), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove28), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-621723) 33554432, #[(⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove69), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove33), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove34), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove35), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove36), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove5), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove6), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove7), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove8), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove37), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove38), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove39), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove40), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove13), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove14), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove15), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove16), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove41), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove42), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove74), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove75), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove45), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-621723) 33554432, #[(⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 44013, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48629, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59135, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113967, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113983, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114169, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114495, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375919, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376059, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380731, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5951, (1, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-1182233) 33554432, #[(⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5951, 8, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48113, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48703, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375911, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378111, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48766, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59327, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378359, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380279, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120571, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380411, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380415, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380731, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380735, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380797, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380927, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove0), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove57), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove58), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove59), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove63), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove17), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove18), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove73), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove20), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove41), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove42), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove43), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove74), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove22), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove23), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove75), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove53), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove54), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove55), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove56), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove25), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove26), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove27), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove28), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove45), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove46), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove47), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove48), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove29), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove30), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove31), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows15552.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05951.vertex5 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows15600
