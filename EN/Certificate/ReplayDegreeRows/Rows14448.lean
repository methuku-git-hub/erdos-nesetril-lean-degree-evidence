module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size5Part004
public import EN.Certificate.ReplayCompact.Counts6Part015
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayCompact.Counts6Part019
public import EN.Certificate.ReplayDegreeMaskMoves.Rows14400
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows14448

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys1 : List PatternKey := [⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (5887 : ActiveMask 4) ReplayCompact.Counts6.actions123 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (5887 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions123 ReplayCompact.Counts6.actionsOK123 _ keysOK1⟩

def keys2 : List PatternKey := [⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsWithActionsOK (6143 : ActiveMask 4) ReplayCompact.Counts6.actions140 keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ keysOK2⟩

def keys3 : List PatternKey := [⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩]

theorem keysOK3 : sharedTargetsWithActionsOK (8191 : ActiveMask 4) ReplayCompact.Counts6.actions151 keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsWithActionsOK_sound (8191 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions151 ReplayCompact.Counts6.actionsOK151 _ keysOK3⟩

def keys4 : List PatternKey := [⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩]

theorem keysOK4 : sharedTargetsWithActionsOK (16383 : ActiveMask 4) ReplayCompact.Counts6.actions154 keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsWithActionsOK_sound (16383 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions154 ReplayCompact.Counts6.actionsOK154 _ keysOK4⟩

def keys5 : List PatternKey := [⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsWithActionsOK (32767 : ActiveMask 4) ReplayCompact.Counts6.actions155 keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsWithActionsOK_sound (32767 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions155 ReplayCompact.Counts6.actionsOK155 _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (39423 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (39423 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (39919 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (39919 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (39935 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (39935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48111 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48127 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (113647 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (113647 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (113663 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (113663 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (375777 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (375777 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (375791 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (375791 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (375807 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (375807 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 375871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (375871 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (375871 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 375934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (375934 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (375934 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 375935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (375935 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (375935 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (376062 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (376062 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (376063 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (376063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (376318 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (376318 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (376319 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (376319 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (376830 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (376830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (376831 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (376831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys1023[17]? = some ⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys1023[18]? = some ⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size5.keys1023_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size5.keys1023[19]? = some ⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[4]? = some ⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[5]? = some ⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[6]? = some ⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[7]? = some ⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[8]? = some ⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[4]? = some ⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[2]? = some ⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[3]? = some ⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[4]? = some ⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[2]? = some ⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[3]? = some ⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[4]? = some ⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[5]? = some ⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[6]? = some ⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[3]? = some ⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[4]? = some ⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[5]? = some ⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 375871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 375871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 375871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 375871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 375871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 375871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 375934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 375935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[2]? = some ⟨7, 375935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[3]? = some ⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[4]? = some ⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[5]? = some ⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[2]? = some ⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[3]? = some ⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[4]? = some ⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[3]? = some ⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[4]? = some ⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[5]? = some ⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[6]? = some ⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-55893) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove203), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove204), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove206), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex2 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 2 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def row1 : WeightedRow := ⟨mkRat (-55893) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def row2 : WeightedRow := ⟨mkRat (-55893) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  rowOK0 H w D hD

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨5887, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-2284125) 67108864, #[(⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 375935, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376062, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376062, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376318, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove195), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-1423191) 67108864, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[2, 0, 0, 0, 0]⟩, -1), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -4), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove125), (target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove143), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove146), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove147), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex0 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-363039) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove216), (target10, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove126), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove127), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove128), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove129), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove134), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove135), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove136), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove137), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex1 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def row6 : WeightedRow := ⟨mkRat (-363039) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 1, 0, 0]⟩, -1), (⟨6, 5887, 0, 5, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  rowOK5 H w D hD

def pattern7 : Pattern :=
  replayPatternAt 3 ⟨1023, (0, 1), (0, 2), #[1, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum5.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-760669) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove217), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove218), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove144), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove130), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove131), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove152), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove145), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove132), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove133), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove219), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove148), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove138), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove139), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove154), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove149), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove140), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove141)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask01023.vertex3 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-760669) 33554432, #[(⟨5, 1023, 0, 1, #[1, 0, 0, 0, 0]⟩, 1), (⟨5, 1023, 0, 1, #[1, 0, 0, 0, 1]⟩, -1), (⟨6, 5887, 5, 6, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, -2), (⟨6, 8191, 0, 2, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 8191, 2, 6, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨6, 16383, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨6, 8191, 2, 12, #[0, 0, 0, 1, 0, 0]⟩, -2), (⟨6, 16383, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, -2), (⟨6, 16383, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨6, 32767, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (300801) 67108864, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (245147) 33554432, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove220), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove187), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove188), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove191), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove192), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def row11 : WeightedRow := ⟨mkRat (245147) 33554432, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 39919, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  rowOK10 H w D hD

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (160747) 16777216, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove222), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove223), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove189), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove205), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove190), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove224), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove193), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove207), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove194), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (160747) 16777216, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39919, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48127, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113647, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113663, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48111, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48127, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 113647, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 113663, 0, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375791, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨5887, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-655821) 16777216, #[(⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 375777, 6, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375934, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 375935, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376063, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 376318, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376062, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376063, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376318, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376319, 1, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 376830, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove212), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove221), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove208), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove196), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove213), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove197), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove209), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove198), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove214), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove199), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove210), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove200), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove215), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove201), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove211), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove202), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨5887, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-94273) 16777216, #[(⟨6, 5887, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 5887, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39423, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 48127, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 113663, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375807, 0, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375871, 0, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 375935, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376063, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -3), (⟨7, 376319, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376831, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove142), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove155), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove156), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove157), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove158), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove159), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove160), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove161), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove162), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove163), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove164), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove165), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove166), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove167), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove168), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove169), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove170), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove171), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove172), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove173), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove174), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove175), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove176), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove177), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove178), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove179), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove180), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove181), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove182), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove183), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove184), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove185), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows14400.maskMove186)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask05887.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows14448
