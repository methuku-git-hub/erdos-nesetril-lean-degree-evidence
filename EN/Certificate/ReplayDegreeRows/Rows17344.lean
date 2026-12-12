module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskMoves.Rows17280
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166
public import EN.Certificate.ReplayPreparedTargets

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows17344

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys0 : List PatternKey := [⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK0 : sharedTargetsWithActionsOK (7103 : ActiveMask 4) ReplayCompact.Counts6.actions146 keys0 = true := by
  decide +kernel

def targetPart0 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys0, sharedTargetsWithActionsOK_sound (7103 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions146 ReplayCompact.Counts6.actionsOK146 _ keysOK0⟩

def keys1 : List PatternKey := [⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩]

theorem keysOK1 : sharedTargetsWithActionsOK (7166 : ActiveMask 4) ReplayCompact.Counts6.actions147 keys1 = true := by
  decide +kernel

def targetPart1 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys1, sharedTargetsWithActionsOK_sound (7166 : ActiveMask 4)
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) ReplayCompact.Counts6.actions147 ReplayCompact.Counts6.actionsOK147 _ keysOK1⟩

def keys2 : List PatternKey := [⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (43903 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (43903 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (44027 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (44027 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44030, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (44030 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (44030 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (45054 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (45054 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (48055 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (48055 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (48117 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (48117 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (48831 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (48831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (48891 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (48891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (48893 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (48893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 48894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (48894 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (48894 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (61311 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (61311 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 61375, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (61375 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (61375 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61438, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (61438 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (61438 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 111595, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (111595 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (111595 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 111999, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (112119 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (112119 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (112126 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (112126 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 114039, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114039, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (114039 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (114039 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 114043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (114045 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (114045 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114170, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (114170 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (114170 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (114491 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (114491 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120575, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 120703, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (120703 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (120703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 120830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (120830 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (120830 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (122619 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (122619 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122687, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (122687 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (122687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122749, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (122749 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (122749 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 122750, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122750, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 128893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (128893 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (128893 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (128958 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (128958 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (128959 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (128959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (129022 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (129022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (259965 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (259965 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 376043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 376043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (376043 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (376043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 380287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380287, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (380287 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (380287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 380407, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380407, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (380407 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (380407 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 380411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (380411 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (380411 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (380799 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (380799 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (380863 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (380863 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (380926 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (380926 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384501, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (384501 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (384501 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (384699 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (384699 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (384703 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (384703 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (384763 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (384763 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 384764, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (384764 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (384764 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (384765 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (384765 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (384767 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (384767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (384959 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (384959 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (385022 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (385022 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (452606 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (452606 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (454463 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (454463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 454525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (454525 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (454525 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (454527 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (454527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (454654 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (454654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (454655 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (454655 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 458685, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 458685, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (458685 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (458685 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def keys62 : List PatternKey := [⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK62 : sharedTargetsOK_seven (458687 : ActiveMask 5) keys62 = true := by
  decide +kernel

def targetPart62 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys62, sharedTargetsOK_seven_sound (458687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK62⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[0]? = some ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[1]? = some ⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[2]? = some ⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[3]? = some ⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[4]? = some ⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[5]? = some ⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[6]? = some ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[7]? = some ⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[8]? = some ⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, targetPart0.property _
    (List.mem_of_getElem? (show keys0[9]? = some ⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[0]? = some ⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[1]? = some ⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[2]? = some ⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, targetPart1.property _
    (List.mem_of_getElem? (show keys1[3]? = some ⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 44030, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 44030, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[1]? = some ⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[2]? = some ⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 48893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[3]? = some ⟨7, 48893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 48894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 61375, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[2]? = some ⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 61438, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 61438, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 111595, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 111999, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[1]? = some ⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 114039, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 114039, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 114039, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 114043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 114043, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 114045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[1]? = some ⟨7, 114170, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 114170, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[2]? = some ⟨7, 114170, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 120575, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 120703, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 120703, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 120830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 120830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 122619, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 122619, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 122619, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 122687, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[2]? = some ⟨7, 122749, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 122749, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[3]? = some ⟨7, 122749, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 122750, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 122750, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 128893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 376043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 376043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 376043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 376043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 380287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 380287, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 380287, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 380407, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 380407, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 380407, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[1]? = some ⟨7, 380407, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 380411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 380411, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[2]? = some ⟨7, 380411, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[3]? = some ⟨7, 380411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[4]? = some ⟨7, 380411, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[5]? = some ⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[1]? = some ⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 384501, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 384501, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[2]? = some ⟨7, 384501, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 384699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 384699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[1]? = some ⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[2]? = some ⟨7, 384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 384764, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 384765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[2]? = some ⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[3]? = some ⟨7, 384765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[4]? = some ⟨7, 384765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[5]? = some ⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[6]? = some ⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 454525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[3]? = some ⟨7, 454525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[4]? = some ⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[5]? = some ⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[1]? = some ⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[2]? = some ⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[3]? = some ⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 458685, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 458685, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[1]? = some ⟨7, 458685, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart62.property _
    (List.mem_of_getElem? (show keys62[0]? = some ⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-558561) 33554432, #[(⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 8, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove58), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove2), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove59), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove4), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove34), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove77), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove60), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove72), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove61), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove12), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove90), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove40), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove51), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove18), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove53), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove69), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove44), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove70), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove57), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove86), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-881595) 67108864, #[(⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 8, 12, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44027, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380407, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove1), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove2), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove3), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove4), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove5), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove7), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove9), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove72), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove11), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove12), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove13), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove62), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove17), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove18), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove19), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove25), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove27), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-113491) 8388608, #[(⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 8, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 44027, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380407, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove63), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove59), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove3), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove4), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove35), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove77), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove7), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove64), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove61), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove11), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove12), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove39), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove40), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove62), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove52), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove53), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove19), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove44), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove56), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove57), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove27), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove47), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex2 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-506261) 33554432, #[(⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 8, 12, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48117, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 3, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 8, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 10, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove33), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove34), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove5), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove35), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove77), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove7), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove37), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove90), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove13), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove39), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove40), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove62), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove41), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove69), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove44), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove45), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove86), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove47), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-126299) 16777216, #[(⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48117, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 10, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove67), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove60), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove9), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove72), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove64), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove61), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove11), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove12), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove37), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove90), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove13), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove39), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove40), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove62), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove70), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove25), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove56), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove57), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove27), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove45), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove86), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove47), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex4 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨7103, (1, 5), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (-506183) 33554432, #[(⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 8, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111595, 1, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 0, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 6, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 8, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 12, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380407, 1, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 8, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 7, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 4, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 3, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 3, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 9, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 14, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove50), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove51), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove17), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove18), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove52), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove53), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove19), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove41), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove69), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove43), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove44), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove54), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove70), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove25), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove56), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove57), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove27), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove45), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove86), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove47), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-556279) 67108864, #[(⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 12, 12, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 43903, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove58), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove2), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove59), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove4), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove34), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove77), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove60), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove72), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove61), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove12), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove90), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove40), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove51), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove18), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove53), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove69), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove78), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove70), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove57), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove71), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-344447) 33554432, #[(⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380407, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove2), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove3), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove5), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove7), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove9), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove72), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove11), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove12), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove13), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove15), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove17), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove18), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove19), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove25), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove27), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (-344447) 33554432, #[(⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 12, 12, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 44027, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61311, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380407, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove0), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove1), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove2), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove3), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove4), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove5), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove7), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove9), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove72), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove11), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove12), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove13), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove15), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove17), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove18), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove19), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove25), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove27), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex1 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-422735) 67108864, #[(⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove0), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove33), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove34), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove5), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove35), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove77), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove7), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove37), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove90), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove13), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove39), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove40), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove15), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove41), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove69), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove43), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove78), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove45), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove71), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove47), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-422735) 67108864, #[(⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 48117, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48831, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114039, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120575, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48894, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61375, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122751, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 376043, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380287, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380799, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384763, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384767, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove0), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove33), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove34), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove5), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove6), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove35), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove77), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove7), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove8), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove37), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove90), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove13), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove14), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove39), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove40), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove15), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove16), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove41), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove69), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove43), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove78), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove45), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove71), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove47), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨7103, (3, 4), (3, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-401299) 33554432, #[(⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7103, 12, 12, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 111595, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120703, 16, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 380407, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380863, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114170, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122687, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122750, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384501, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384703, 10, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384765, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384959, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 384764, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454463, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454527, 17, 17, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 454654, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454655, 18, 18, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove49), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove50), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove51), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove17), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove18), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove52), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove53), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove19), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove20), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove41), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove69), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove21), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove22), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove43), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove78), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove23), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove24), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove54), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove70), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove25), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove73), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove56), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove57), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove27), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove28), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove45), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove71), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove29), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove30), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove47), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove48), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove31), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove32)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07103.vertex5 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-1460343) 67108864, #[(⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove92), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove100), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove108), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove109), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove116), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex0 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-655855) 33554432, #[(⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 44030, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 45054, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114045, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120830, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384699, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 452606, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove124), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove93), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove128), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove101), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove132), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove109), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove134), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove136), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove117), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex1 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1933119) 67108864, #[(⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 48055, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove140), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove94), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove125), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove95), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove142), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove102), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove129), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove103), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove144), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove110), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove133), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove111), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove146), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove118), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove137), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove119), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex2 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨7166, (0, 2), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-569631) 33554432, #[(⟨6, 7166, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 7166, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 48055, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48893, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61438, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112119, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122619, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122878, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114491, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380411, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 380926, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112126, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122749, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 129022, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128893, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 384765, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 385022, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128958, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454525, 14, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 454654, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 259965, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458685, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 458687, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove91), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove148), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove96), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove126), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove97), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove141), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove98), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove127), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove99), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove149), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove104), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove130), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove105), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove143), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove106), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove131), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove107), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove150), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove112), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove134), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove113), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove145), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove114), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove135), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove115), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove151), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove120), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove138), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove121), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove147), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove122), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove139), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows17280.maskMove123)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask07166.vertex3 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows17344
