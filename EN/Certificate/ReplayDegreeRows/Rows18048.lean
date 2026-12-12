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
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18048

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (15870 : ActiveMask 4) ReplayCompact.Counts6.actions152 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (15870 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions152 ReplayCompact.Counts6.actionsOK152 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (111614 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (111614 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (112638 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (112638 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (114557 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (114557 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (260094 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (260094 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (384763 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (384763 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (522238 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (522238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sevenTargetsWithImagesOK (1015743 : ActiveMask 5) ReplayCompact.Counts7.images1040 keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sevenTargetsWithImagesOK_sound (1015743 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1040 ReplayCompact.Counts7.imagesOK1040 _ keysOK9⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[8]? = some ⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[9]? = some ⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[10]? = some ⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[6]? = some ⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[7]? = some ⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[8]? = some ⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[9]? = some ⟨7, 114557, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[10]? = some ⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[11]? = some ⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[12]? = some ⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[13]? = some ⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[14]? = some ⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[15]? = some ⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[16]? = some ⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[12]? = some ⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[13]? = some ⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[14]? = some ⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[15]? = some ⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[16]? = some ⟨7, 129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[17]? = some ⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[18]? = some ⟨7, 129022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[6]? = some ⟨7, 260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 384763, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 384763, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 384763, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[11]? = some ⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[12]? = some ⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[13]? = some ⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[14]? = some ⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[15]? = some ⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[16]? = some ⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[6]? = some ⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[7]? = some ⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[8]? = some ⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[9]? = some ⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[10]? = some ⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-773879) 67108864, #[(⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove0), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove14), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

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
  replayPatternAt 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-582085) 67108864, #[(⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove0), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove33), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove35), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove37), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove39), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove14), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove41), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove43), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove45), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove46), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-1146457) 67108864, #[(⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove49), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove50), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove37), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove52), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove39), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove14), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove54), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove45), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove55), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove46), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove56), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def row3 : WeightedRow := ⟨mkRat (-1146457) 67108864, #[(⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  rowOK2 H w D hD

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-505571) 16777216, #[(⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove58), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove14), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1079219) 33554432, #[(⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove58), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove33), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove59), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove37), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove60), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove14), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove41), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove61), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove45), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove46), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove62), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-105823) 8388608, #[(⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove63), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove64), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove66), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove55), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove46), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-105823) 8388608, #[(⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 111614, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-222719) 16777216, #[(⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove49), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove50), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove37), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove52), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove13), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove60), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove14), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove54), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove45), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove55), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove46), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove56), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove62), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex4 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-222719) 16777216, #[(⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 11, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 13, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-445025) 67108864, #[(⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove58), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove1), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove9), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove68), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove69), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove17), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove25), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex0 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-129571) 8388608, #[(⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111614, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove58), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove33), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove2), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove35), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove70), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove10), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove71), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove69), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove41), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove18), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove43), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove45), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove26), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove72), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex1 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-765583) 67108864, #[(⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove73), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove64), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove66), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove55), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove72), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-47247) 8388608, #[(⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove73), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove74), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove35), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove75), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove68), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove71), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove69), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove76), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove43), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove56), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-765583) 67108864, #[(⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 111614, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove73), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove64), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove3), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove34), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove4), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove51), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove11), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove38), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove12), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove66), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove19), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove42), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove20), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove55), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove27), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove72), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove28), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨15870, (0, 2), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-47247) 8388608, #[(⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15870, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111614, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114557, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112638, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260094, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove73), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove74), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove5), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove35), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove6), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove65), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove7), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove36), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove8), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove75), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove68), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove71), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove69), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove53), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove15), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove40), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove16), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove76), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove21), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove43), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove22), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove67), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove23), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove44), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove24), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove56), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove29), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove47), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove30), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove57), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove31), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove48), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove32)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15870.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18048
