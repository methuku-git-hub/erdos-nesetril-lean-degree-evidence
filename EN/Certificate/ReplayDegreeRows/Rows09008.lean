module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayDegreeMaskMoves.Rows08832
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows09008

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (2939 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (2939 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (2940 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (2940 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (3963 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (3963 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (3964 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (3964 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (6643 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (6643 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (7090 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (7090 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (7155 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (7155 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (7804 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (7804 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (7861 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (7861 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (7866 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (7866 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (7869 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (7869 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (7927 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (7927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (7932 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (7932 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (8125 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (8125 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (39654 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (39654 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 39670, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (39670 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (39670 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (40563 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (40563 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (40564 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (40564 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (40567 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (40567 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (40572 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (40572 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (40695 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (40695 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (40698 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (40698 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 42223, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (42223 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (42223 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (42234 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (42234 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (42479 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (42479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (42492 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (42492 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44011, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (44011 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (44011 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (44404 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (44404 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (44412 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (44412 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 44527, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (44527 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (44527 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (44536 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (44536 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (44540 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (44540 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (44857 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (44857 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (44859 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (44859 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (44923 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (44923 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48044, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (48044 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (48044 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48060, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (48060 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (48060 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (48821 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (48821 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (48823 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (48823 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (48824 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (48824 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (48826 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (48826 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (48887 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (48887 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (48890 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (48890 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 59063, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (59063 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (59063 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (59066 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (59066 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 59127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (59127 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (59127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (59130 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (59130 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 61111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (61111 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (61111 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (61112 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (61112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 61113, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (61113 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (61113 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (61175 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (61175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (61176 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (61176 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (61177 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (61177 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (61179 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (61179 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def keys56 : List PatternKey := [⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK56 : sharedTargetsOK_seven (61180 : ActiveMask 5) keys56 = true := by
  decide +kernel

def targetPart56 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys56, sharedTargetsOK_seven_sound (61180 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK56⟩

def keys57 : List PatternKey := [⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK57 : sharedTargetsOK_seven (61181 : ActiveMask 5) keys57 = true := by
  decide +kernel

def targetPart57 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys57, sharedTargetsOK_seven_sound (61181 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK57⟩

def keys58 : List PatternKey := [⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK58 : sharedTargetsOK_seven (61183 : ActiveMask 5) keys58 = true := by
  decide +kernel

def targetPart58 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys58, sharedTargetsOK_seven_sound (61183 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK58⟩

def keys59 : List PatternKey := [⟨7, 61244, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK59 : sharedTargetsOK_seven (61244 : ActiveMask 5) keys59 = true := by
  decide +kernel

def targetPart59 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys59, sharedTargetsOK_seven_sound (61244 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK59⟩

def keys60 : List PatternKey := [⟨7, 61245, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61245, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK60 : sharedTargetsOK_seven (61245 : ActiveMask 5) keys60 = true := by
  decide +kernel

def targetPart60 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys60, sharedTargetsOK_seven_sound (61245 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK60⟩

def keys61 : List PatternKey := [⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK61 : sharedTargetsOK_seven (61247 : ActiveMask 5) keys61 = true := by
  decide +kernel

def targetPart61 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys61, sharedTargetsOK_seven_sound (61247 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK61⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[74]? = some ⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[79]? = some ⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[80]? = some ⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[81]? = some ⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[82]? = some ⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[83]? = some ⟨6, 955, 3, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[84]? = some ⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[86]? = some ⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[87]? = some ⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[88]? = some ⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys955_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys955[89]? = some ⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys956[3]? = some ⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys956[4]? = some ⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys956_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys956[5]? = some ⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[1]? = some ⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[2]? = some ⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[1]? = some ⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[1]? = some ⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[1]? = some ⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[2]? = some ⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[1]? = some ⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[1]? = some ⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[1]? = some ⟨7, 39654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[2]? = some ⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[3]? = some ⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[1]? = some ⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[2]? = some ⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 39670, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[3]? = some ⟨7, 39670, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[1]? = some ⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[1]? = some ⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[2]? = some ⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 42223, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[1]? = some ⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[2]? = some ⟨7, 42223, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[3]? = some ⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[4]? = some ⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[5]? = some ⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[6]? = some ⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 44011, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 44011, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[6]? = some ⟨7, 44011, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[1]? = some ⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 44527, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[1]? = some ⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[2]? = some ⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[3]? = some ⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[1]? = some ⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[1]? = some ⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[2]? = some ⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[3]? = some ⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[1]? = some ⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[2]? = some ⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[3]? = some ⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[4]? = some ⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[5]? = some ⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[6]? = some ⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[1]? = some ⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[2]? = some ⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[3]? = some ⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[1]? = some ⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 48044, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[2]? = some ⟨7, 48044, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[1]? = some ⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 48060, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[2]? = some ⟨7, 48060, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[4]? = some ⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[5]? = some ⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[6]? = some ⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[1]? = some ⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[1]? = some ⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[2]? = some ⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[3]? = some ⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 59063, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[1]? = some ⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[2]? = some ⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[3]? = some ⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[1]? = some ⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 59127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 61111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[1]? = some ⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[2]? = some ⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[3]? = some ⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 61113, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[1]? = some ⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[1]? = some ⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[2]? = some ⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[1]? = some ⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[2]? = some ⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[3]? = some ⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[4]? = some ⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target159 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target160 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[1]? = some ⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target161 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[2]? = some ⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target162 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[3]? = some ⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target163 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[4]? = some ⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target164 : VerifiedReplayKey :=
  ⟨⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[5]? = some ⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target165 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target166 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target167 : VerifiedReplayKey :=
  ⟨⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target168 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[0]? = some ⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target169 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[1]? = some ⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target170 : VerifiedReplayKey :=
  ⟨⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart56.property _
    (List.mem_of_getElem? (show keys56[2]? = some ⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target171 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[0]? = some ⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target172 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[1]? = some ⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target173 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[2]? = some ⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target174 : VerifiedReplayKey :=
  ⟨⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart57.property _
    (List.mem_of_getElem? (show keys57[3]? = some ⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target175 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[0]? = some ⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target176 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[1]? = some ⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target177 : VerifiedReplayKey :=
  ⟨⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart58.property _
    (List.mem_of_getElem? (show keys58[2]? = some ⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target178 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart59.property _
    (List.mem_of_getElem? (show keys59[0]? = some ⟨7, 61244, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target179 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[0]? = some ⟨7, 61245, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target180 : VerifiedReplayKey :=
  ⟨⟨7, 61245, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart60.property _
    (List.mem_of_getElem? (show keys60[1]? = some ⟨7, 61245, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target181 : VerifiedReplayKey :=
  ⟨⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart61.property _
    (List.mem_of_getElem? (show keys61[0]? = some ⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 4), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-1789585) 33554432, #[(⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 1, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 6, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 7, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 4, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 9, 14, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove243), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove232), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove257), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove252), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target160, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove256), (target165, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target168, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target171, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove253), (target175, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 4 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-737441) 67108864, #[(⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (645827) 16777216, #[(⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 8, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 3, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove228), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex1 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (239589) 8388608, #[(⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (-3188485) 33554432, #[(⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 9, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 4, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 4, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (2262649) 67108864, #[(⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 39654, 1, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 7, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 2, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 3, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove232), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨955, (0, 4), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (539733) 33554432, #[(⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42479, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44527, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 5, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44923, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48887, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 4, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 9, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove233), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove229), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target161, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target163, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target166, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target169, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target172, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target173, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target176, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex5 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (-649387) 16777216, #[(⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove159), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove160), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove161), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove176), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove177), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex0 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def row8 : WeightedRow := ⟨mkRat (-649387) 16777216, #[(⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2939, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3963, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (-126753) 4194304, #[(⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 9, 9, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 6643, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7155, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 7927, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove193), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove162), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove194), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove163), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove201), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove178), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove202), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove179), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex2 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (-532689) 8388608, #[(⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7861, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7869, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8125, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40563, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40567, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 40695, 12, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -4), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove192), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove209), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove164), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove210), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove165), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove195), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove166), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove196), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove167), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove213), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove180), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove214), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove181), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove203), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove182), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove204), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove183), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex3 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨955, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-137771) 33554432, #[(⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove217), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove218), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove168), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove219), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove169), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove197), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove170), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove198), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove171), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove211), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove172), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove212), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove173), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove199), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove174), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove200), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove175), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove220), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove184), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove221), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove185), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove205), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove186), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove206), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove187), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove215), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove188), (target164, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove216), (target167, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove189), (target170, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove207), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove190), (target174, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove208), (target177, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove191)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00955.vertex4 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def row12 : WeightedRow := ⟨mkRat (-137771) 33554432, #[(⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 955, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 39654, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42223, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42479, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 39670, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44011, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44527, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44857, 13, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44859, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44923, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48821, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48823, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48887, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48044, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59063, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59127, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48060, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61111, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61175, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61179, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61180, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61181, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61183, 15, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  rowOK11 H w D hD

def pattern13 : Pattern :=
  replayPatternAt 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row13 : WeightedRow := ⟨mkRat (-914039) 33554432, #[(⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 956, 2, 2, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := [(target13, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove258), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove259), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove260), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove261), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove262), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove263), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove264), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove265), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove266), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove267), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove268), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove269), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove270), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove271), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove272), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove273), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove274), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove275), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove276), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove277), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove278), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove279), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove280), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove281), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove282), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove283), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove284), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove285), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove286), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove287), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove288), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove289), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove290)]

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex0 witnesses13 row13 = true := by
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (-1970723991638398327212119527536608677) 12144133315005644969679264602004652032, #[(⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 956, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 2940, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 3964, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 42234, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 42492, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59066, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59130, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target12, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove258), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove291), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove260), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove292), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove262), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove293), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove264), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove294), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove266), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove295), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove268), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove296), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove270), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove297), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove272), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove298), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove274), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove299), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove276), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove300), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove278), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove301), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove280), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove302), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove282), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove303), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove284), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove304), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove286), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove305), (target162, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove288), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove306), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove290)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex1 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨956, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-3867249) 33554432, #[(⟨6, 956, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 956, 2, 2, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 7090, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7866, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7932, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40564, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40572, 6, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 40698, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44404, 5, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44412, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44536, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44540, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48824, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48826, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48826, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48890, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61112, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61113, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61176, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61177, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61245, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61247, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target11, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove258), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove307), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove261), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove292), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove262), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove308), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove265), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove294), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove266), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove309), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove269), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove296), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove270), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove310), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove273), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove298), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove274), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove311), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove277), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove300), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove278), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove312), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove281), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove302), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove282), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove313), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove285), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove304), (target159, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove286), (target178, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove314), (target179, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove289), (target180, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove306), (target181, EN.Certificate.ReplayDegreeMaskMoves.Rows08832.maskMove290)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956.vertex2 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows09008
