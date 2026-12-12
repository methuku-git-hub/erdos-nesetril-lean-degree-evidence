module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11136
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows11296

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨7, 6653, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (6653 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (6653 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (7087 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (7087 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (7150 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (7150 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 7165, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (7165 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (7165 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 7166, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (7166 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (7166 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (15341 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (15341 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 15357, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (15357 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (15357 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39659, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (39659 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (39659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (39675 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (39675 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (44014 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (44014 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (44526 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (44526 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48125, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (48125 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (48125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (58997 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (58997 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (59005 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (59005 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 59067, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (59067 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (59067 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (59130 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (59130 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (59133 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (59133 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59134, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (59134 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (59134 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (111598 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (111598 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (111599 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (111599 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (113657 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (113657 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 113978, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113978, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (113978 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (113978 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (113979 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (113979 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114042, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (114042 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (114042 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114044, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (114044 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (114044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (114170 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (114170 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114171, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 114490, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (114555 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (114555 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (114556 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (114556 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (114557 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (114557 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (114558 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (114558 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[95]? = some ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[96]? = some ⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[101]? = some ⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[102]? = some ⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[103]? = some ⟨6, 1789, 4, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[104]? = some ⟨6, 1789, 4, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[105]? = some ⟨6, 1789, 4, 5, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[107]? = some ⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[108]? = some ⟨6, 1789, 4, 6, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[109]? = some ⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[110]? = some ⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[111]? = some ⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[112]? = some ⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1789_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1789[119]? = some ⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 6653, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 7165, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 7166, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 15357, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 39659, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 39659, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 44027, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 44030, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 48117, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[4]? = some ⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48125, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[5]? = some ⟨7, 48125, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 59005, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 59005, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 59067, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 59067, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 59134, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 59134, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[3]? = some ⟨7, 59134, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 61181, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 111598, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[2]? = some ⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 113978, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 113978, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 113978, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[3]? = some ⟨7, 113978, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[2]? = some ⟨7, 113979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[3]? = some ⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[4]? = some ⟨7, 113979, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 113979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[5]? = some ⟨7, 113979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 114042, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 114042, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[4]? = some ⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[5]? = some ⟨7, 114043, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 114044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 114044, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 114044, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 114045, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[3]? = some ⟨7, 114045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[4]? = some ⟨7, 114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[5]? = some ⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[3]? = some ⟨7, 114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 114171, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[5]? = some ⟨7, 114171, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 114490, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 114490, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 114490, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[2]? = some ⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[3]? = some ⟨7, 114491, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[2]? = some ⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 114557, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 114559, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1455959) 67108864, #[(⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove196), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-1455959) 67108864, #[(⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1749701) 33554432, #[(⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-583297) 33554432, #[(⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-358269) 16777216, #[(⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (60155) 33554432, #[(⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111598, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove223), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove224), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-570601) 33554432, #[(⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove196), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove197), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove154), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-570601) 33554432, #[(⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-151635) 4194304, #[(⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 5, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113979, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114042, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114044, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114045, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114170, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove224), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove199), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-1998009) 67108864, #[(⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 6, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-773439) 67108864, #[(⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7087, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove172), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1109379) 67108864, #[(⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 6, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7150, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15341, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove188), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove173), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-241621) 16777216, #[(⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 39659, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove225), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove174), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove189), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove146), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove175), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1001021) 33554432, #[(⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39659, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44014, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48117, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44526, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111598, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113657, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove209), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove176), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove190), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove150), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove177), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove198), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove178), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove191), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove179), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex4 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-252509) 8388608, #[(⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 58997, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59067, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113978, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114042, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114044, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114556, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114558, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove201), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove180), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove192), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove181), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove211), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove182), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove193), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove183), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove202), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove184), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove194), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove185), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove200), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove186), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove195), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove187), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨1789, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-633473) 8388608, #[(⟨6, 1789, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1789, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 6653, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7165, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7166, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15357, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39675, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48125, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48055, 5, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111599, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113659, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59005, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59133, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59134, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113979, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 5, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114555, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove139), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove140), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove141), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove142), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove143), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove144), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove145), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove218), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove147), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove148), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove149), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove219), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove151), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove152), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove153), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove208), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove155), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove156), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove157), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove158), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove159), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove160), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove161), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove162), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove163), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove164), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove165), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove166), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove167), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove168), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove169), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove170), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows11136.maskMove171)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01789.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows11296
