module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayCompact.Counts7Part130
public import EN.Certificate.ReplayDegreeMaskMoves.Rows18048
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18064

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (15870 : ActiveMask 4) ReplayCompact.Counts6.actions152 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (112638 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (112638 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 112639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (114557 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (114557 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (260094 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (260094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (376311 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (376311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (384763 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (384763 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (384767 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (384767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (454655 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (454655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (522238 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (522238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sevenTargetsWithImagesOK (1015743 : ActiveMask 5) ReplayCompact.Counts7.images1040 keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sevenTargetsWithImagesOK_sound (1015743 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1040 ReplayCompact.Counts7.imagesOK1040 _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sevenTargetsWithImagesOK (1015807 : ActiveMask 5) ReplayCompact.Counts7.images1041 keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sevenTargetsWithImagesOK_sound (1015807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1041 ReplayCompact.Counts7.imagesOK1041 _ keysOK25⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 112639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 114557, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[5]? = some ⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[6]? = some ⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[7]? = some ⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[8]? = some ⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[9]? = some ⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-80705) 67108864, #[(⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove77), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove78), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove79), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove80), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-80705) 67108864, #[(⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove77), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove78), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove79), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove80), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-80705) 67108864, #[(⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove77), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove78), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove79), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove80), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-80705) 67108864, #[(⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 112638, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove77), (target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove78), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove79), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove80), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-5707) 2097152, #[(⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove49), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove50), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove82), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove83), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove84), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove39), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove79), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove85), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove54), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove86), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove55), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove72), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove87), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove88), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def row5 : WeightedRow := ⟨mkRat (-5707) 2097152, #[(⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129022, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522238, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 260094, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015743, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  rowOK4 H w D hD

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1762361) 67108864, #[(⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove89), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove90), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove91), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove92), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove93), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove94), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove95), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove96), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-1762361) 67108864, #[(⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove89), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove90), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove91), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove92), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove93), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove94), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove95), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove96), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-1294121) 67108864, #[(⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove89), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove64), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove97), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove66), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove98), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove72), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove96), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove99), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-625153) 33554432, #[(⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove89), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove74), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove35), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove100), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove92), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove101), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove93), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove76), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove102), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove87), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove99), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-1294121) 67108864, #[(⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111614, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove89), (target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove64), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove97), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove66), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove98), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove72), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove96), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove99), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-625153) 33554432, #[(⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove89), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove74), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove35), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove100), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove92), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove101), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove93), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove76), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove102), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove87), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove81), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove99), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1366503) 67108864, #[(⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove103), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove104), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove132), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-1366503) 67108864, #[(⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1384379) 67108864, #[(⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove136), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-1384379) 67108864, #[(⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  rowOK14 H w D hD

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

end EN.Certificate.ReplayDegreeRows.Rows18064
