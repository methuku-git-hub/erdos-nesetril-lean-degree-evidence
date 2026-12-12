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

namespace EN.Certificate.ReplayDegreeRows.Rows18128

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (15871 : ActiveMask 4) ReplayCompact.Counts6.actions153 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (15871 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions153 ReplayCompact.Counts6.actionsOK153 _ keysOK0⟩

def keys1 : List PatternKey := [⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsOK_seven (111615 : ActiveMask 5) keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsOK_seven_sound (111615 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (112639 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (112639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (113659 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (113659 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 114559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (114559 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (114559 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (114686 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (114686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (129023 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (129023 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 131007, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (131007 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (131007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (260095 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (260095 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 376311, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (376311 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (376311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (384767 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (384767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 454655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (454655 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (454655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (522238 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (522238 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 522239, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (522239 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (522239 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sevenTargetsWithImagesOK (1015743 : ActiveMask 5) ReplayCompact.Counts7.images1040 keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sevenTargetsWithImagesOK_sound (1015743 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1040 ReplayCompact.Counts7.imagesOK1040 _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sevenTargetsWithImagesOK (1015807 : ActiveMask 5) ReplayCompact.Counts7.images1041 keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sevenTargetsWithImagesOK_sound (1015807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) ReplayCompact.Counts7.images1041 ReplayCompact.Counts7.imagesOK1041 _ keysOK17⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[10]? = some ⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[11]? = some ⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[12]? = some ⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[13]? = some ⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[14]? = some ⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[5]? = some ⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[6]? = some ⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[7]? = some ⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[8]? = some ⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[9]? = some ⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 114559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 114559, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[3]? = some ⟨7, 114559, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[4]? = some ⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[5]? = some ⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[6]? = some ⟨7, 114559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[7]? = some ⟨7, 114559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[8]? = some ⟨7, 114559, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[9]? = some ⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[10]? = some ⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[11]? = some ⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[12]? = some ⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[13]? = some ⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[14]? = some ⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[15]? = some ⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[16]? = some ⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[17]? = some ⟨7, 114559, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[18]? = some ⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[19]? = some ⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[20]? = some ⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[21]? = some ⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 129023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 129023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[4]? = some ⟨7, 129023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[5]? = some ⟨7, 129023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[6]? = some ⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[7]? = some ⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[8]? = some ⟨7, 129023, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[9]? = some ⟨7, 129023, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[10]? = some ⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[11]? = some ⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[3]? = some ⟨7, 131007, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[4]? = some ⟨7, 131007, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[5]? = some ⟨7, 131007, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[6]? = some ⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[7]? = some ⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[8]? = some ⟨7, 131007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[9]? = some ⟨7, 131007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 131007, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[10]? = some ⟨7, 131007, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[5]? = some ⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 376311, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 376311, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 376311, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 376311, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[7]? = some ⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[8]? = some ⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[9]? = some ⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[10]? = some ⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 384767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 384767, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 384767, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 384767, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 384767, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[7]? = some ⟨7, 384767, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[8]? = some ⟨7, 384767, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[9]? = some ⟨7, 384767, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[10]? = some ⟨7, 384767, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[11]? = some ⟨7, 384767, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[12]? = some ⟨7, 384767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[13]? = some ⟨7, 384767, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[14]? = some ⟨7, 384767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[15]? = some ⟨7, 384767, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[16]? = some ⟨7, 384767, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[17]? = some ⟨7, 384767, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[18]? = some ⟨7, 384767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[19]? = some ⟨7, 384767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[20]? = some ⟨7, 384767, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[21]? = some ⟨7, 384767, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[22]? = some ⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 385022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[4]? = some ⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[5]? = some ⟨7, 385022, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[6]? = some ⟨7, 385022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[7]? = some ⟨7, 385022, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[8]? = some ⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[9]? = some ⟨7, 385022, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 454655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 454655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[6]? = some ⟨7, 454655, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[7]? = some ⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[8]? = some ⟨7, 454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[9]? = some ⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[10]? = some ⟨7, 454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[11]? = some ⟨7, 454655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[12]? = some ⟨7, 454655, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[13]? = some ⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[2]? = some ⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[3]? = some ⟨7, 458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[4]? = some ⟨7, 458687, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[5]? = some ⟨7, 458687, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[6]? = some ⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[7]? = some ⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[8]? = some ⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[9]? = some ⟨7, 458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[10]? = some ⟨7, 458687, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[11]? = some ⟨7, 458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[12]? = some ⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[13]? = some ⟨7, 458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[14]? = some ⟨7, 458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[15]? = some ⟨7, 458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[16]? = some ⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[17]? = some ⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[18]? = some ⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[19]? = some ⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[20]? = some ⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[21]? = some ⟨7, 458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 522238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 522238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 522239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[8]? = some ⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[9]? = some ⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target182 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[10]? = some ⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target183 : VerifiedReplayKey :=
  ⟨⟨7, 522239, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[11]? = some ⟨7, 522239, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target184 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target185 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target186 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target187 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target188 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[4]? = some ⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target189 : VerifiedReplayKey :=
  ⟨⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[5]? = some ⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target190 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target191 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target192 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target193 : VerifiedReplayKey :=
  ⟨⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1743965) 67108864, #[(⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113659, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove197), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove203), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove204), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove205), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove206), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove207), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove150), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove202), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove208), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-659221) 16777216, #[(⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 0, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 1, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114686, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015807, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove197), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove163), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove209), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove174), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove199), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove118), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove204), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove210), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove126), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove206), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove196), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove162), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove188), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target186, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove208), (target190, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex3 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-490057) 16777216, #[(⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 10, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove104), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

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
  replayPatternAt 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1273279) 67108864, #[(⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove155), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove157), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove174), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove159), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove161), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove211), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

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
  replayPatternAt 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1803097) 67108864, #[(⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove211), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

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
  replayPatternAt 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-1363557) 67108864, #[(⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113659, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 11, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove163), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove173), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove174), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove211), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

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
  replayPatternAt 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-693183) 33554432, #[(⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113659, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove168), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove157), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove173), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove174), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove143), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove169), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove161), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove211), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 4 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-695959) 33554432, #[(⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 12, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 15, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove212), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove159), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove169), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove161), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove151), (target184, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target188, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove211), (target191, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex5 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 5 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-2729557) 67108864, #[(⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove104), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 0 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-2518117) 67108864, #[(⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove155), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove193), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove158), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove159), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove195), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove178), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex1 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 1 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-129235) 4194304, #[(⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 113659, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 0, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove137), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove138), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove213), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove214), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove178), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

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
  replayPatternAt 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-1655861) 67108864, #[(⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 113659, 3, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 2, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 2, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove163), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove156), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove139), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove140), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove164), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove158), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove213), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove214), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove178), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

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
  replayPatternAt 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-2210751) 67108864, #[(⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 113659, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 0, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove215), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove193), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove141), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove142), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove164), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove116), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove158), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove117), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove213), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove144), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove216), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove195), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove214), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove178), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex4 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 4 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨15871, (0, 2), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-1941923) 67108864, #[(⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 113659, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129023, 3, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 0, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376311, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 0, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 1, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114686, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 131007, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 260095, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 2, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522239, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 522238, 1, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 0, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015743, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 2, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove153), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove212), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove159), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove145), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove146), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove165), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove160), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove147), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove148), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove216), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove195), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove149), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove182), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove166), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove183), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove214), (target185, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target189, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove178), (target192, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex5 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 5 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨15871, (2, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1612831) 67108864, #[(⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target14, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove103), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove104), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove105), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove106), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove107), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove108), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove109), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove110), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove111), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove112), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove113), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove114), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove115), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove170), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove171), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove180), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove119), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove120), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove121), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove122), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove123), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove124), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove125), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove181), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove127), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove128), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove129), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove175), (target182, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove131), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove176), (target183, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove133), (target187, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove177), (target193, EN.Certificate.ReplayDegreeMaskMoves.Rows18048.maskMove135)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask15871.vertex0 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 0 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def row15 : WeightedRow := ⟨mkRat (-1612831) 67108864, #[(⟨6, 15871, 10, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 15871, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 111615, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112639, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114559, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114559, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 129023, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 131007, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 260095, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 522239, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 1015743, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 1015807, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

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

end EN.Certificate.ReplayDegreeRows.Rows18128
