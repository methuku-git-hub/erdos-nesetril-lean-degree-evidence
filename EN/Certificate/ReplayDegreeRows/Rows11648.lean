module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11520
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows11648

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (6840 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (6840 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (6841 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (6841 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (6904 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (6904 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7864 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7864 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (7865 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (7865 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7866 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7866 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (15796 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (15796 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (15797 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (15797 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (39540 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (39540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (40564 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (40564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (42232 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (42232 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (42234 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (43814 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (43814 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (44280 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (44280 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (44337 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (44337 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44339, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (44339 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (44339 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (44342 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (44342 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (44466 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (44466 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (44472 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (44472 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (44473 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (44473 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (44474 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (44474 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (44536 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (44536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (48560 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (48560 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (48561 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (48561 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (48564 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (48564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (48565 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (48565 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (48624 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (48624 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (48628 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (48628 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 48756, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (48756 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (48756 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (48824 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (48824 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (59066 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (59066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111980, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (111980 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (111980 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 111981, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (111981 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (111981 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (111988 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (111988 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (111990 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (111990 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (113969 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (113969 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (113970 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (113970 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113971, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (113971 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (113971 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (113974 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (113974 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (114034 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (114034 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (114035 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (114035 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (114036 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (114036 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (114038 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (114038 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 114040, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (114040 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (114040 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (120383 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (120383 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (120443 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (120443 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (120444 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (120444 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120445, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (120445 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (120445 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[10]? = some ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[11]? = some ⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[13]? = some ⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[14]? = some ⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1880, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1880_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1880[15]? = some ⟨6, 1880, 3, 8, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1881[1]? = some ⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1881[2]? = some ⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1881[3]? = some ⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1881[4]? = some ⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1881_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1881[11]? = some ⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 44337, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44339, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 44339, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[7]? = some ⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[8]? = some ⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[9]? = some ⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 44536, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[4]? = some ⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 48756, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 111980, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 111980, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 111981, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 113970, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[4]? = some ⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[5]? = some ⟨7, 113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[6]? = some ⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[7]? = some ⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 113971, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 113971, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[4]? = some ⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 114040, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 120445, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 120445, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1413977) 33554432, #[(⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove213), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove214), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-1413977) 33554432, #[(⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 7864, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove143), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove161), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove213), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove169), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove214), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-7068881) 33554432, #[(⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48564, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 15796, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114034, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove215), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove192), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove216), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove154), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove155), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove207), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove217), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove196), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove163), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove197), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove187), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove170), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove218), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove210), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove174), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove191), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-6681897) 33554432, #[(⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove219), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove220), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove221), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove222), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove223), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove224), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove201), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-771807) 4194304, #[(⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove219), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove225), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove178), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove226), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove221), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove217), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove184), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove222), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove223), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove186), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove204), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove224), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove227), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove228), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-11384389) 33554432, #[(⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove219), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove229), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove193), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove220), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove221), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove195), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove217), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove230), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove223), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove197), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove204), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove201), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove227), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove199), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove228), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-11384389) 33554432, #[(⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 6840, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove219), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove229), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove193), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove194), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove220), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove221), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove195), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove217), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove230), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove223), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove197), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove204), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove198), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove201), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove227), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove199), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove228), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-771807) 4194304, #[(⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 6840, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42232, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44337, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48560, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove219), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove225), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove177), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove178), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove179), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove226), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove181), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove221), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove182), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove217), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove184), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove222), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove185), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove223), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove186), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove204), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove188), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove224), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove227), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove190), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove228), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1880, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-6681897) 33554432, #[(⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1880, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 6840, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44337, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42232, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48560, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44472, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7864, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111980, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15796, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48564, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114034, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120383, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove219), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove144), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove145), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove146), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove147), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove148), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove149), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove150), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove151), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove152), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove153), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove220), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove221), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove156), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove157), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove158), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove159), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove160), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove222), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove162), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove223), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove164), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove165), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove166), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove167), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove168), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove224), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove201), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove171), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove172), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove173), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove202), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove175)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01880.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-841363) 67108864, #[(⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove231), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove232), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove233), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove234), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove235), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove236), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove237), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove238), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove239), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove240), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove241), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove242), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove243), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove244), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove245), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove246), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove247), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove248), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove249), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove250), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove251), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove252), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove253), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove254), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove255), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove257), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove258), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove259), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove260), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove261), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove262), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove263)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-841363) 67108864, #[(⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1881, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove231), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove232), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove233), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove234), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove235), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove236), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove237), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove238), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove239), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove240), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove241), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove242), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove243), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove244), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove245), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove246), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove247), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove248), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove249), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove250), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove251), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove252), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove253), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove254), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove255), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove256), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove257), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove258), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove259), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove260), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove261), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove262), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove263)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1156087) 33554432, #[(⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1881, 0, 0, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6904, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15797, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove264), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove265), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove234), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove266), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove235), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove267), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove238), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove268), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove239), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove269), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove242), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove270), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove243), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove271), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove246), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove272), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove247), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove273), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove250), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove274), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove251), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove275), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove254), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove276), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove255), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove277), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove258), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove278), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove259), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove262), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove280), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove263)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-771639) 67108864, #[(⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111981, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove231), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove281), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove236), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove282), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove237), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove267), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove238), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove268), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove239), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove283), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove244), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove284), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove245), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove271), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove246), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove272), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove247), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove285), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove252), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove286), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove253), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove275), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove254), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove276), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove255), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove287), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove260), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove288), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove261), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove262), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove280), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove263)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-771639) 67108864, #[(⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39540, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44466, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111981, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113969, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114035, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove231), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove281), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove236), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove282), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove237), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove267), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove238), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove268), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove239), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove283), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove244), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove284), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove245), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove271), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove246), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove272), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove247), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove285), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove252), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove286), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove253), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove275), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove254), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove276), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove255), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove287), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove260), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove288), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove261), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove262), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove280), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove263)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1881, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-718235) 67108864, #[(⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1881, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 43814, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48624, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44280, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48628, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44472, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113970, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113974, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111988, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111990, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114036, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114038, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48824, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120443, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120444, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120447, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove264), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove289), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove248), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove290), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove249), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove273), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove250), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove274), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove251), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove285), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove252), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove286), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove253), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove275), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove254), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove276), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove255), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove291), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove256), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove292), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove257), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove277), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove258), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove278), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove259), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove287), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove260), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove288), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove261), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove279), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove262), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove280), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove263)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1881, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2465469) 33554432, #[(⟨6, 1881, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1881, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6841, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7865, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15797, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44474, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44339, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44473, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48561, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48565, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48756, 6, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111981, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113971, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114035, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44342, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48624, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44536, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48628, 6, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59066, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111990, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113970, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113974, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114036, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114038, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114040, 6, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120445, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 6, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove264), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove232), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove233), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove234), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove235), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove236), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove237), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove238), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove239), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove240), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove241), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove242), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove243), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove244), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove245), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove246), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove247), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove248), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove249), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove250), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove251), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove252), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove253), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove254), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove255), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove256), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove257), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove258), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove259), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove260), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove261), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove262), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11520.maskMove263)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses15 row15 = true := by
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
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

end EN.Certificate.ReplayDegreeRows.Rows11648
