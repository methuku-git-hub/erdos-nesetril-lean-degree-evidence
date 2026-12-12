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
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows18080

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 112639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 376311, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (376311 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (376311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 384767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (384767 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (384767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (454655 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (454655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (522238 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (522238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sevenTargetsWithImagesOK (1015743 : ActiveMask 5) ReplayCompact.Counts7.images1040 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sevenTargetsWithImagesOK_sound (1015743 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1040 ReplayCompact.Counts7.imagesOK1040 _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sevenTargetsWithImagesOK (1015807 : ActiveMask 5) ReplayCompact.Counts7.images1041 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sevenTargetsWithImagesOK_sound (1015807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1041 ReplayCompact.Counts7.imagesOK1041 _ keysOK17⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 112639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 114559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 114559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[12]? = some ⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[13]? = some ⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[14]? = some ⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 114686, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 131007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 131007, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 131007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 376311, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 384767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 384767, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 384767, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[11]? = some ⟨7, 384767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 385022, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 385022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 454655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨7, 454655, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[10]? = some ⟨7, 458687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[11]? = some ⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[12]? = some ⟨7, 458687, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[13]? = some ⟨7, 458687, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 522239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[8]? = some ⟨7, 522239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1384379) 67108864, #[(⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove136), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-1384379) 67108864, #[(⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 454655, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -6), (⟨7, 522239, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 114686, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-970821) 33554432, #[(⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove104), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove132), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove154), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1763927) 67108864, #[(⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove155), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove157), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove158), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove159), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove161), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove162), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-865291) 33554432, #[(⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove154), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1345165) 67108864, #[(⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113659, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 385022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove163), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove164), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove158), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove132), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove162), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove154), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 3 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-78785) 4194304, #[(⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove167), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove168), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove157), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove164), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove158), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove169), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove161), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove132), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove162), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove154), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def row7 : WeightedRow := ⟨mkRat (-78785) 4194304, #[(⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 11, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 15, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  rowOK6 H w D hD

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-812131) 67108864, #[(⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove103), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove104), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove170), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove171), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove132), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def row9 : WeightedRow := ⟨mkRat (-812131) 67108864, #[(⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  rowOK8 H w D hD

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-19679) 2097152, #[(⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove172), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 2 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1220367) 67108864, #[(⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove172), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove163), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove173), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove170), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove174), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove171), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove132), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove162), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-19679) 2097152, #[(⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113659, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove172), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove130), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 1), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1220367) 67108864, #[(⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 11, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 522239, 0, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove172), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove163), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove173), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove170), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove174), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove171), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove132), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove162), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove134), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove152), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1399351) 33554432, #[(⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove104), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-554153) 16777216, #[(⟨6, 15871, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove155), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove157), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove158), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove159), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove161), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove162), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove178), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows18080
