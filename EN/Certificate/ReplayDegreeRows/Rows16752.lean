module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayDegreeMaskMoves.Rows16704
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows16752

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (6654 : ActiveMask 4) ReplayCompact.Counts6.actions141 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (6655 : ActiveMask 4) ReplayCompact.Counts6.actions142 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (41982 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (41982 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (41983 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (41983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (43006 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (43006 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 43007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (43007 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (43007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (48051 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (48051 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48115 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48115 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48765 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (59390 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (59390 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (59391 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (59391 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (112118 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (112118 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (114166 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (114166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (114489 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (114489 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (120574 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (120574 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (120831 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (120831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (128892 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (128892 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (259964 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (259964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 376039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (376039 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (376039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (378366 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (378366 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (378367 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (378367 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (378878 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (378878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (378879 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (378879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (380795 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (380795 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (380798 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (380798 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (380927 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (380927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (425917 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (425917 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (425919 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (425919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (425983 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (425983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨7, 43007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 43007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 376039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 376039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-253757) 33554432, #[(⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove72), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-120805) 67108864, #[(⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove33), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove34), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove36), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove38), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove40), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove73), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove66), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove70), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove67), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove46), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove48), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def row2 : WeightedRow := ⟨mkRat (-120805) 67108864, #[(⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48051, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK1 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (2, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-253757) 33554432, #[(⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380926, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380798, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380926, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove72), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-412143) 67108864, #[(⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove74), (target6, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove58), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove59), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove35), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove37), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove60), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove61), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove39), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove41), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove51), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove53), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove43), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove45), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove55), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove57), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove47), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove49), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-412143) 67108864, #[(⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41982, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43006, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-681749) 67108864, #[(⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove72), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-681749) 67108864, #[(⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove72), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-681749) 67108864, #[(⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨6654, (2, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-681749) 67108864, #[(⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48051, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48765, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59390, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114489, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378366, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378878, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112118, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120574, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120830, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128892, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380798, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380926, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 259964, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425919, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove72), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove1), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove2), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove3), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove4), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove5), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove6), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove7), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove8), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove9), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove10), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove11), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove12), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove13), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove14), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove15), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove16), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove17), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove18), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove19), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove20), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove21), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove22), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove23), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove24), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove25), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove26), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove27), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove28), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove29), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove30), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove31), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06654.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-854609) 67108864, #[(⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove100), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove101), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove102), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove105), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove106), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove109), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove110), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove113), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove114), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove117), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove118), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove121), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove122), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove125), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove126), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove129), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove130), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (-854609) 67108864, #[(⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 41983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-805175) 67108864, #[(⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-805175) 67108864, #[(⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def row14 : WeightedRow := ⟨mkRat (-805175) 67108864, #[(⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  rowOK13 H w D hD

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨6655, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-805175) 67108864, #[(⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 48115, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59391, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376039, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 378367, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 378879, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114166, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 120831, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380795, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 380799, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 380927, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 425917, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 425919, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 425983, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove133), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove134), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove103), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove135), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove104), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove136), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove107), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove137), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove108), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove138), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove111), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove139), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove112), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove140), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove115), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove141), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove116), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove142), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove119), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove143), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove120), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove144), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove123), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove145), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove124), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove146), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove127), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove147), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove128), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove148), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove131), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove149), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows16704.maskMove132)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask06655.vertex2 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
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

end EN.Certificate.ReplayDegreeRows.Rows16752
