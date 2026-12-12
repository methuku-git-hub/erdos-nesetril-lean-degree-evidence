module

public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayDegreeMaskMoves.Rows12864
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012

@[expose] public section

namespace EN.Certificate.ReplayDegreeRows.Rows12944

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def keys2 : List PatternKey := [⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK2 : sharedTargetsOK_seven (7100 : ActiveMask 5) keys2 = true := by
  decide +kernel

def targetPart2 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys2, sharedTargetsOK_seven_sound (7100 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK2⟩

def keys3 : List PatternKey := [⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK3 : sharedTargetsOK_seven (8124 : ActiveMask 5) keys3 = true := by
  decide +kernel

def targetPart3 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys3, sharedTargetsOK_seven_sound (8124 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK3⟩

def keys4 : List PatternKey := [⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK4 : sharedTargetsOK_seven (15276 : ActiveMask 5) keys4 = true := by
  decide +kernel

def targetPart4 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys4, sharedTargetsOK_seven_sound (15276 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK4⟩

def keys5 : List PatternKey := [⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK5 : sharedTargetsOK_seven (15804 : ActiveMask 5) keys5 = true := by
  decide +kernel

def targetPart5 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys5, sharedTargetsOK_seven_sound (15804 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK5⟩

def keys6 : List PatternKey := [⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK6 : sharedTargetsOK_seven (16316 : ActiveMask 5) keys6 = true := by
  decide +kernel

def targetPart6 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys6, sharedTargetsOK_seven_sound (16316 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK6⟩

def keys7 : List PatternKey := [⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK7 : sharedTargetsOK_seven (44007 : ActiveMask 5) keys7 = true := by
  decide +kernel

def targetPart7 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys7, sharedTargetsOK_seven_sound (44007 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK7⟩

def keys8 : List PatternKey := [⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK8 : sharedTargetsOK_seven (44287 : ActiveMask 5) keys8 = true := by
  decide +kernel

def targetPart8 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys8, sharedTargetsOK_seven_sound (44287 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK8⟩

def keys9 : List PatternKey := [⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK9 : sharedTargetsOK_seven (44405 : ActiveMask 5) keys9 = true := by
  decide +kernel

def targetPart9 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys9, sharedTargetsOK_seven_sound (44405 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK9⟩

def keys10 : List PatternKey := [⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK10 : sharedTargetsOK_seven (44463 : ActiveMask 5) keys10 = true := by
  decide +kernel

def targetPart10 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys10, sharedTargetsOK_seven_sound (44463 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK10⟩

def keys11 : List PatternKey := [⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK11 : sharedTargetsOK_seven (44479 : ActiveMask 5) keys11 = true := by
  decide +kernel

def targetPart11 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys11, sharedTargetsOK_seven_sound (44479 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK11⟩

def keys12 : List PatternKey := [⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK12 : sharedTargetsOK_seven (44535 : ActiveMask 5) keys12 = true := by
  decide +kernel

def targetPart12 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys12, sharedTargetsOK_seven_sound (44535 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK12⟩

def keys13 : List PatternKey := [⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK13 : sharedTargetsOK_seven (44541 : ActiveMask 5) keys13 = true := by
  decide +kernel

def targetPart13 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys13, sharedTargetsOK_seven_sound (44541 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK13⟩

def keys14 : List PatternKey := [⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK14 : sharedTargetsOK_seven (44543 : ActiveMask 5) keys14 = true := by
  decide +kernel

def targetPart14 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys14, sharedTargetsOK_seven_sound (44543 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK14⟩

def keys15 : List PatternKey := [⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK15 : sharedTargetsOK_seven (44922 : ActiveMask 5) keys15 = true := by
  decide +kernel

def targetPart15 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys15, sharedTargetsOK_seven_sound (44922 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK15⟩

def keys16 : List PatternKey := [⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK16 : sharedTargetsOK_seven (44927 : ActiveMask 5) keys16 = true := by
  decide +kernel

def targetPart16 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys16, sharedTargetsOK_seven_sound (44927 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK16⟩

def keys17 : List PatternKey := [⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK17 : sharedTargetsOK_seven (48631 : ActiveMask 5) keys17 = true := by
  decide +kernel

def targetPart17 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys17, sharedTargetsOK_seven_sound (48631 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK17⟩

def keys18 : List PatternKey := [⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK18 : sharedTargetsOK_seven (48639 : ActiveMask 5) keys18 = true := by
  decide +kernel

def targetPart18 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys18, sharedTargetsOK_seven_sound (48639 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK18⟩

def keys19 : List PatternKey := [⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK19 : sharedTargetsOK_seven (48759 : ActiveMask 5) keys19 = true := by
  decide +kernel

def targetPart19 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys19, sharedTargetsOK_seven_sound (48759 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK19⟩

def keys20 : List PatternKey := [⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK20 : sharedTargetsOK_seven (48767 : ActiveMask 5) keys20 = true := by
  decide +kernel

def targetPart20 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys20, sharedTargetsOK_seven_sound (48767 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK20⟩

def keys21 : List PatternKey := [⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK21 : sharedTargetsOK_seven (48820 : ActiveMask 5) keys21 = true := by
  decide +kernel

def targetPart21 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys21, sharedTargetsOK_seven_sound (48820 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK21⟩

def keys22 : List PatternKey := [⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK22 : sharedTargetsOK_seven (48828 : ActiveMask 5) keys22 = true := by
  decide +kernel

def targetPart22 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys22, sharedTargetsOK_seven_sound (48828 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK22⟩

def keys23 : List PatternKey := [⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK23 : sharedTargetsOK_seven (48891 : ActiveMask 5) keys23 = true := by
  decide +kernel

def targetPart23 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys23, sharedTargetsOK_seven_sound (48891 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK23⟩

def keys24 : List PatternKey := [⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK24 : sharedTargetsOK_seven (48895 : ActiveMask 5) keys24 = true := by
  decide +kernel

def targetPart24 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys24, sharedTargetsOK_seven_sound (48895 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK24⟩

def keys25 : List PatternKey := [⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK25 : sharedTargetsOK_seven (49084 : ActiveMask 5) keys25 = true := by
  decide +kernel

def targetPart25 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys25, sharedTargetsOK_seven_sound (49084 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK25⟩

def keys26 : List PatternKey := [⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK26 : sharedTargetsOK_seven (59324 : ActiveMask 5) keys26 = true := by
  decide +kernel

def targetPart26 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys26, sharedTargetsOK_seven_sound (59324 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK26⟩

def keys27 : List PatternKey := [⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK27 : sharedTargetsOK_seven (61112 : ActiveMask 5) keys27 = true := by
  decide +kernel

def targetPart27 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys27, sharedTargetsOK_seven_sound (61112 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK27⟩

def keys28 : List PatternKey := [⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK28 : sharedTargetsOK_seven (61244 : ActiveMask 5) keys28 = true := by
  decide +kernel

def targetPart28 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys28, sharedTargetsOK_seven_sound (61244 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK28⟩

def keys29 : List PatternKey := [⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK29 : sharedTargetsOK_seven (61372 : ActiveMask 5) keys29 = true := by
  decide +kernel

def targetPart29 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys29, sharedTargetsOK_seven_sound (61372 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK29⟩

def keys30 : List PatternKey := [⟨7, 111983, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK30 : sharedTargetsOK_seven (111983 : ActiveMask 5) keys30 = true := by
  decide +kernel

def targetPart30 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys30, sharedTargetsOK_seven_sound (111983 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK30⟩

def keys31 : List PatternKey := [⟨7, 111999, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK31 : sharedTargetsOK_seven (111999 : ActiveMask 5) keys31 = true := by
  decide +kernel

def targetPart31 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys31, sharedTargetsOK_seven_sound (111999 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK31⟩

def keys32 : List PatternKey := [⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK32 : sharedTargetsOK_seven (112110 : ActiveMask 5) keys32 = true := by
  decide +kernel

def targetPart32 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys32, sharedTargetsOK_seven_sound (112110 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK32⟩

def keys33 : List PatternKey := [⟨7, 112123, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK33 : sharedTargetsOK_seven (112123 : ActiveMask 5) keys33 = true := by
  decide +kernel

def targetPart33 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys33, sharedTargetsOK_seven_sound (112123 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK33⟩

def keys34 : List PatternKey := [⟨7, 112127, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK34 : sharedTargetsOK_seven (112127 : ActiveMask 5) keys34 = true := by
  decide +kernel

def targetPart34 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys34, sharedTargetsOK_seven_sound (112127 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK34⟩

def keys35 : List PatternKey := [⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK35 : sharedTargetsOK_seven (114043 : ActiveMask 5) keys35 = true := by
  decide +kernel

def targetPart35 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys35, sharedTargetsOK_seven_sound (114043 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK35⟩

def keys36 : List PatternKey := [⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK36 : sharedTargetsOK_seven (114047 : ActiveMask 5) keys36 = true := by
  decide +kernel

def targetPart36 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys36, sharedTargetsOK_seven_sound (114047 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK36⟩

def keys37 : List PatternKey := [⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK37 : sharedTargetsOK_seven (114171 : ActiveMask 5) keys37 = true := by
  decide +kernel

def targetPart37 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys37, sharedTargetsOK_seven_sound (114171 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK37⟩

def keys38 : List PatternKey := [⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK38 : sharedTargetsOK_seven (114175 : ActiveMask 5) keys38 = true := by
  decide +kernel

def targetPart38 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys38, sharedTargetsOK_seven_sound (114175 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK38⟩

def keys39 : List PatternKey := [⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK39 : sharedTargetsOK_seven (114490 : ActiveMask 5) keys39 = true := by
  decide +kernel

def targetPart39 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys39, sharedTargetsOK_seven_sound (114490 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK39⟩

def keys40 : List PatternKey := [⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK40 : sharedTargetsOK_seven (114554 : ActiveMask 5) keys40 = true := by
  decide +kernel

def targetPart40 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys40, sharedTargetsOK_seven_sound (114554 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK40⟩

def keys41 : List PatternKey := [⟨7, 120443, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK41 : sharedTargetsOK_seven (120443 : ActiveMask 5) keys41 = true := by
  decide +kernel

def targetPart41 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys41, sharedTargetsOK_seven_sound (120443 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK41⟩

def keys42 : List PatternKey := [⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK42 : sharedTargetsOK_seven (120447 : ActiveMask 5) keys42 = true := by
  decide +kernel

def targetPart42 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys42, sharedTargetsOK_seven_sound (120447 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK42⟩

def keys43 : List PatternKey := [⟨7, 120571, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK43 : sharedTargetsOK_seven (120571 : ActiveMask 5) keys43 = true := by
  decide +kernel

def targetPart43 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys43, sharedTargetsOK_seven_sound (120571 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK43⟩

def keys44 : List PatternKey := [⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK44 : sharedTargetsOK_seven (120575 : ActiveMask 5) keys44 = true := by
  decide +kernel

def targetPart44 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys44, sharedTargetsOK_seven_sound (120575 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK44⟩

def keys45 : List PatternKey := [⟨7, 122619, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK45 : sharedTargetsOK_seven (122619 : ActiveMask 5) keys45 = true := by
  decide +kernel

def targetPart45 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys45, sharedTargetsOK_seven_sound (122619 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK45⟩

def keys46 : List PatternKey := [⟨7, 122623, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK46 : sharedTargetsOK_seven (122623 : ActiveMask 5) keys46 = true := by
  decide +kernel

def targetPart46 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys46, sharedTargetsOK_seven_sound (122623 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK46⟩

def keys47 : List PatternKey := [⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK47 : sharedTargetsOK_seven (122682 : ActiveMask 5) keys47 = true := by
  decide +kernel

def targetPart47 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys47, sharedTargetsOK_seven_sound (122682 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK47⟩

def keys48 : List PatternKey := [⟨7, 122686, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK48 : sharedTargetsOK_seven (122686 : ActiveMask 5) keys48 = true := by
  decide +kernel

def targetPart48 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys48, sharedTargetsOK_seven_sound (122686 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK48⟩

def keys49 : List PatternKey := [⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK49 : sharedTargetsOK_seven (122687 : ActiveMask 5) keys49 = true := by
  decide +kernel

def targetPart49 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys49, sharedTargetsOK_seven_sound (122687 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK49⟩

def keys50 : List PatternKey := [⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK50 : sharedTargetsOK_seven (122746 : ActiveMask 5) keys50 = true := by
  decide +kernel

def targetPart50 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys50, sharedTargetsOK_seven_sound (122746 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK50⟩

def keys51 : List PatternKey := [⟨7, 122750, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK51 : sharedTargetsOK_seven (122750 : ActiveMask 5) keys51 = true := by
  decide +kernel

def targetPart51 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys51, sharedTargetsOK_seven_sound (122750 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK51⟩

def keys52 : List PatternKey := [⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK52 : sharedTargetsOK_seven (122751 : ActiveMask 5) keys52 = true := by
  decide +kernel

def targetPart52 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys52, sharedTargetsOK_seven_sound (122751 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK52⟩

def keys53 : List PatternKey := [⟨7, 122878, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK53 : sharedTargetsOK_seven (122878 : ActiveMask 5) keys53 = true := by
  decide +kernel

def targetPart53 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys53, sharedTargetsOK_seven_sound (122878 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK53⟩

def keys54 : List PatternKey := [⟨7, 122879, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK54 : sharedTargetsOK_seven (122879 : ActiveMask 5) keys54 = true := by
  decide +kernel

def targetPart54 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys54, sharedTargetsOK_seven_sound (122879 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK54⟩

def keys55 : List PatternKey := [⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, ⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩]

theorem keysOK55 : sharedTargetsOK_seven (128831 : ActiveMask 5) keys55 = true := by
  decide +kernel

def targetPart55 : {l : List PatternKey // ∀ k ∈ l, ∃ K, serialize K = k} :=
  ⟨keys55, sharedTargetsOK_seven_sound (128831 : ActiveMask 5)
    (ReplayMin.Minimum7.minimum _ (by decide +kernel)) _ keysOK55⟩

def target0 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[199]? = some ⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target1 : VerifiedReplayKey :=
  ⟨⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys1919_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys1919[200]? = some ⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target2 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[1]? = some ⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target3 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[2]? = some ⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target4 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[3]? = some ⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩ from rfl))⟩

def target5 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[5]? = some ⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩ from rfl))⟩

def target6 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[6]? = some ⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩ from rfl))⟩

def target7 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[7]? = some ⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩ from rfl))⟩

def target8 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[8]? = some ⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩ from rfl))⟩

def target9 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[9]? = some ⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target10 : VerifiedReplayKey :=
  ⟨⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, EN.Certificate.ReplayCatalogueKeys.Size6.keys2012_valid _
    (List.mem_of_getElem? (show EN.Certificate.ReplayCatalogueKeys.Size6.keys2012[16]? = some ⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target11 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[0]? = some ⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target12 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[1]? = some ⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target13 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[2]? = some ⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target14 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[3]? = some ⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target15 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[4]? = some ⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target16 : VerifiedReplayKey :=
  ⟨⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart2.property _
    (List.mem_of_getElem? (show keys2[5]? = some ⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target17 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[0]? = some ⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target18 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[1]? = some ⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target19 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[2]? = some ⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target20 : VerifiedReplayKey :=
  ⟨⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart3.property _
    (List.mem_of_getElem? (show keys3[3]? = some ⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target21 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[0]? = some ⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target22 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[1]? = some ⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target23 : VerifiedReplayKey :=
  ⟨⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart4.property _
    (List.mem_of_getElem? (show keys4[2]? = some ⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target24 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[0]? = some ⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target25 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[1]? = some ⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target26 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[2]? = some ⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target27 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[3]? = some ⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target28 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[4]? = some ⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target29 : VerifiedReplayKey :=
  ⟨⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart5.property _
    (List.mem_of_getElem? (show keys5[5]? = some ⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target30 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[0]? = some ⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target31 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[1]? = some ⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target32 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[2]? = some ⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target33 : VerifiedReplayKey :=
  ⟨⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart6.property _
    (List.mem_of_getElem? (show keys6[3]? = some ⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target34 : VerifiedReplayKey :=
  ⟨⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart7.property _
    (List.mem_of_getElem? (show keys7[0]? = some ⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target35 : VerifiedReplayKey :=
  ⟨⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart8.property _
    (List.mem_of_getElem? (show keys8[0]? = some ⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target36 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[0]? = some ⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target37 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[1]? = some ⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target38 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[2]? = some ⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target39 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[3]? = some ⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target40 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[4]? = some ⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target41 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[5]? = some ⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target42 : VerifiedReplayKey :=
  ⟨⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart9.property _
    (List.mem_of_getElem? (show keys9[6]? = some ⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target43 : VerifiedReplayKey :=
  ⟨⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart10.property _
    (List.mem_of_getElem? (show keys10[0]? = some ⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target44 : VerifiedReplayKey :=
  ⟨⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart11.property _
    (List.mem_of_getElem? (show keys11[0]? = some ⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target45 : VerifiedReplayKey :=
  ⟨⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart12.property _
    (List.mem_of_getElem? (show keys12[0]? = some ⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target46 : VerifiedReplayKey :=
  ⟨⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart13.property _
    (List.mem_of_getElem? (show keys13[0]? = some ⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target47 : VerifiedReplayKey :=
  ⟨⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart14.property _
    (List.mem_of_getElem? (show keys14[0]? = some ⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target48 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[0]? = some ⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target49 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[1]? = some ⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target50 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[2]? = some ⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target51 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[3]? = some ⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target52 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[4]? = some ⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target53 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[5]? = some ⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target54 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[6]? = some ⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target55 : VerifiedReplayKey :=
  ⟨⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart15.property _
    (List.mem_of_getElem? (show keys15[7]? = some ⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target56 : VerifiedReplayKey :=
  ⟨⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart16.property _
    (List.mem_of_getElem? (show keys16[0]? = some ⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target57 : VerifiedReplayKey :=
  ⟨⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart17.property _
    (List.mem_of_getElem? (show keys17[0]? = some ⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target58 : VerifiedReplayKey :=
  ⟨⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart18.property _
    (List.mem_of_getElem? (show keys18[0]? = some ⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target59 : VerifiedReplayKey :=
  ⟨⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart19.property _
    (List.mem_of_getElem? (show keys19[0]? = some ⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target60 : VerifiedReplayKey :=
  ⟨⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart20.property _
    (List.mem_of_getElem? (show keys20[0]? = some ⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target61 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[0]? = some ⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target62 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[1]? = some ⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target63 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[2]? = some ⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target64 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[3]? = some ⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target65 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[4]? = some ⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target66 : VerifiedReplayKey :=
  ⟨⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart21.property _
    (List.mem_of_getElem? (show keys21[5]? = some ⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target67 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[0]? = some ⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target68 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[1]? = some ⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target69 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[2]? = some ⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target70 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[3]? = some ⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target71 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[4]? = some ⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target72 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[5]? = some ⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target73 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[6]? = some ⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target74 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[7]? = some ⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target75 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[8]? = some ⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target76 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[9]? = some ⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target77 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[10]? = some ⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target78 : VerifiedReplayKey :=
  ⟨⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart22.property _
    (List.mem_of_getElem? (show keys22[11]? = some ⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target79 : VerifiedReplayKey :=
  ⟨⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart23.property _
    (List.mem_of_getElem? (show keys23[0]? = some ⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target80 : VerifiedReplayKey :=
  ⟨⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart24.property _
    (List.mem_of_getElem? (show keys24[0]? = some ⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target81 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[0]? = some ⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target82 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[1]? = some ⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target83 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[2]? = some ⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target84 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[3]? = some ⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target85 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[4]? = some ⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target86 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[5]? = some ⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target87 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[6]? = some ⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target88 : VerifiedReplayKey :=
  ⟨⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart25.property _
    (List.mem_of_getElem? (show keys25[7]? = some ⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target89 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[0]? = some ⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target90 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[1]? = some ⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target91 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[2]? = some ⟨7, 59324, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target92 : VerifiedReplayKey :=
  ⟨⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart26.property _
    (List.mem_of_getElem? (show keys26[3]? = some ⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target93 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[0]? = some ⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target94 : VerifiedReplayKey :=
  ⟨⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart27.property _
    (List.mem_of_getElem? (show keys27[1]? = some ⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target95 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[0]? = some ⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target96 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[1]? = some ⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target97 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[2]? = some ⟨7, 61244, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target98 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[3]? = some ⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target99 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[4]? = some ⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target100 : VerifiedReplayKey :=
  ⟨⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart28.property _
    (List.mem_of_getElem? (show keys28[5]? = some ⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target101 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[0]? = some ⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target102 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[1]? = some ⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target103 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[2]? = some ⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target104 : VerifiedReplayKey :=
  ⟨⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart29.property _
    (List.mem_of_getElem? (show keys29[3]? = some ⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target105 : VerifiedReplayKey :=
  ⟨⟨7, 111983, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart30.property _
    (List.mem_of_getElem? (show keys30[0]? = some ⟨7, 111983, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target106 : VerifiedReplayKey :=
  ⟨⟨7, 111999, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart31.property _
    (List.mem_of_getElem? (show keys31[0]? = some ⟨7, 111999, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target107 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[0]? = some ⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target108 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[1]? = some ⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target109 : VerifiedReplayKey :=
  ⟨⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart32.property _
    (List.mem_of_getElem? (show keys32[2]? = some ⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target110 : VerifiedReplayKey :=
  ⟨⟨7, 112123, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart33.property _
    (List.mem_of_getElem? (show keys33[0]? = some ⟨7, 112123, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target111 : VerifiedReplayKey :=
  ⟨⟨7, 112127, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart34.property _
    (List.mem_of_getElem? (show keys34[0]? = some ⟨7, 112127, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target112 : VerifiedReplayKey :=
  ⟨⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart35.property _
    (List.mem_of_getElem? (show keys35[0]? = some ⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target113 : VerifiedReplayKey :=
  ⟨⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart36.property _
    (List.mem_of_getElem? (show keys36[0]? = some ⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target114 : VerifiedReplayKey :=
  ⟨⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart37.property _
    (List.mem_of_getElem? (show keys37[0]? = some ⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target115 : VerifiedReplayKey :=
  ⟨⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart38.property _
    (List.mem_of_getElem? (show keys38[0]? = some ⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target116 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[0]? = some ⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target117 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[1]? = some ⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target118 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[2]? = some ⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target119 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[3]? = some ⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target120 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[4]? = some ⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target121 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[5]? = some ⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target122 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[6]? = some ⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target123 : VerifiedReplayKey :=
  ⟨⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart39.property _
    (List.mem_of_getElem? (show keys39[7]? = some ⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target124 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[0]? = some ⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target125 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[1]? = some ⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target126 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[2]? = some ⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target127 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[3]? = some ⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target128 : VerifiedReplayKey :=
  ⟨⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart40.property _
    (List.mem_of_getElem? (show keys40[4]? = some ⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target129 : VerifiedReplayKey :=
  ⟨⟨7, 120443, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart41.property _
    (List.mem_of_getElem? (show keys41[0]? = some ⟨7, 120443, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target130 : VerifiedReplayKey :=
  ⟨⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart42.property _
    (List.mem_of_getElem? (show keys42[0]? = some ⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target131 : VerifiedReplayKey :=
  ⟨⟨7, 120571, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart43.property _
    (List.mem_of_getElem? (show keys43[0]? = some ⟨7, 120571, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target132 : VerifiedReplayKey :=
  ⟨⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart44.property _
    (List.mem_of_getElem? (show keys44[0]? = some ⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target133 : VerifiedReplayKey :=
  ⟨⟨7, 122619, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart45.property _
    (List.mem_of_getElem? (show keys45[0]? = some ⟨7, 122619, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target134 : VerifiedReplayKey :=
  ⟨⟨7, 122623, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart46.property _
    (List.mem_of_getElem? (show keys46[0]? = some ⟨7, 122623, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target135 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[0]? = some ⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target136 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[1]? = some ⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target137 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[2]? = some ⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target138 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[3]? = some ⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target139 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[4]? = some ⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target140 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[5]? = some ⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target141 : VerifiedReplayKey :=
  ⟨⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart47.property _
    (List.mem_of_getElem? (show keys47[6]? = some ⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target142 : VerifiedReplayKey :=
  ⟨⟨7, 122686, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart48.property _
    (List.mem_of_getElem? (show keys48[0]? = some ⟨7, 122686, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target143 : VerifiedReplayKey :=
  ⟨⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart49.property _
    (List.mem_of_getElem? (show keys49[0]? = some ⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target144 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[0]? = some ⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target145 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[1]? = some ⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target146 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[2]? = some ⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target147 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[3]? = some ⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target148 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[4]? = some ⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target149 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[5]? = some ⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target150 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[6]? = some ⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target151 : VerifiedReplayKey :=
  ⟨⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart50.property _
    (List.mem_of_getElem? (show keys50[7]? = some ⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target152 : VerifiedReplayKey :=
  ⟨⟨7, 122750, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart51.property _
    (List.mem_of_getElem? (show keys51[0]? = some ⟨7, 122750, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target153 : VerifiedReplayKey :=
  ⟨⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart52.property _
    (List.mem_of_getElem? (show keys52[0]? = some ⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target154 : VerifiedReplayKey :=
  ⟨⟨7, 122878, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart53.property _
    (List.mem_of_getElem? (show keys53[0]? = some ⟨7, 122878, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target155 : VerifiedReplayKey :=
  ⟨⟨7, 122879, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart54.property _
    (List.mem_of_getElem? (show keys54[0]? = some ⟨7, 122879, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target156 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[0]? = some ⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target157 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[1]? = some ⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def target158 : VerifiedReplayKey :=
  ⟨⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, targetPart55.property _
    (List.mem_of_getElem? (show keys55[2]? = some ⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩ from rfl))⟩

def pattern0 : Pattern :=
  replayPatternAt 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row0 : WeightedRow := ⟨mkRat (-394051) 67108864, #[(⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 8, 10, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 44007, 13, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44287, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44535, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44543, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48631, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48639, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 111999, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112123, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112127, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122686, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := [(target1, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove78), (target34, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove49), (target35, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove79), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove5), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove6), (target45, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove35), (target47, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove36), (target57, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove7), (target58, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove8), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove51), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove80), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove13), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove14), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove39), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove40), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove15), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove16), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove53), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove54), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove21), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove22), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove43), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove44), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove23), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove24), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove55), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove56), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove29), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove30), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove48), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove32)]

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex3 witnesses0 row0 = true := by
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

def pattern1 : Pattern :=
  replayPatternAt 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row1 : WeightedRow := ⟨mkRat (-696147) 67108864, #[(⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122619, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove78), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove57), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove58), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove9), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove10), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove37), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove38), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove11), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove12), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove51), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove80), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove13), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove14), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove39), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove40), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove15), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove16), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove59), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove60), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove25), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove26), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove45), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove46), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove27), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove28), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove55), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove56), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove29), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove30), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove48), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove32)]

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses1 row1 = true := by
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

def pattern2 : Pattern :=
  replayPatternAt 4 ⟨1919, (1, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row2 : WeightedRow := ⟨mkRat (-696147) 67108864, #[(⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 1919, 8, 10, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 44463, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44479, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48759, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48767, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44541, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44927, 10, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48891, 5, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48895, 10, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111983, 10, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 111999, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114043, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114047, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112123, 5, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112127, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114171, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114175, 10, 13, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120443, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120447, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 120571, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 120575, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122619, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122623, 9, 12, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122686, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122687, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122750, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122751, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122878, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122879, 14, 16, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := [(target0, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove78), (target43, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove57), (target44, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove58), (target46, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove9), (target56, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove10), (target59, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove37), (target60, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove38), (target79, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove11), (target80, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove12), (target105, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove51), (target106, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove80), (target110, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove13), (target111, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove14), (target112, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove39), (target113, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove40), (target114, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove15), (target115, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove16), (target129, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove59), (target130, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove60), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove25), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove26), (target131, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove45), (target132, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove46), (target133, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove27), (target134, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove28), (target142, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove55), (target143, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove56), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove29), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove30), (target152, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove47), (target153, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove48), (target154, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove31), (target155, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove32)]

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01919.vertex4 witnesses2 row2 = true := by
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

def pattern3 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row3 : WeightedRow := ⟨mkRat (-1655787) 33554432, #[(⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses3 row3 = true := by
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

def pattern4 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row4 : WeightedRow := ⟨mkRat (891433) 67108864, #[(⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove120), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove124), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses4 row4 = true := by
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 1 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

def pattern5 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row5 : WeightedRow := ⟨mkRat (184180516918461969862186257589209559) 6072066657502822484839632301002326016, #[(⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove140), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove141), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses5 row5 = true := by
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

def pattern6 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row6 : WeightedRow := ⟨mkRat (-1655787) 33554432, #[(⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 2, #[0, 0, 0, 1, 0, 0]⟩, -1), (⟨7, 7100, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 0, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := [(target4, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target11, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target36, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses6 row6 = true := by
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

def pattern7 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row7 : WeightedRow := ⟨mkRat (891433) 67108864, #[(⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 11, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 8124, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 1, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := [(target3, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target15, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove120), (target17, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target39, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target48, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target42, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove124), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target53, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target107, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses7 row7 = true := by
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

def pattern8 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 3), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row8 : WeightedRow := ⟨mkRat (508893) 16777216, #[(⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15276, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61244, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 15804, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 9, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := [(target2, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove87), (target21, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target24, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target28, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target30, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target61, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target67, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target75, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target81, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target65, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target72, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target78, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target86, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target90, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target116, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target121, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target124, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target93, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove140), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target96, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove141), (target135, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target99, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target138, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target141, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove133), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target102, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target144, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target149, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target156, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses8 row8 = true := by
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

def pattern9 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row9 : WeightedRow := ⟨mkRat (416695) 33554432, #[(⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := [(target9, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target12, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses9 row9 = true := by
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

def pattern10 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row10 : WeightedRow := ⟨mkRat (591543) 16777216, #[(⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 3, #[0, 1, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := [(target8, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target16, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove120), (target18, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove145), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove146), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex1 witnesses10 row10 = true := by
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

def pattern11 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row11 : WeightedRow := ⟨mkRat (-479596235152887216952767864835738199) 13856374333745918986868891555570122752, #[(⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 3, #[0, 0, 1, 0, 0, 0]⟩, -1), (⟨7, 15276, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 7, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := [(target7, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target22, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove136), (target25, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove90), (target29, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove121), (target31, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove138), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove125), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove140), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove141), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove146), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex2 witnesses11 row11 = true := by
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

def pattern12 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row12 : WeightedRow := ⟨mkRat (-3343739) 67108864, #[(⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := [(target6, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove147), (target14, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove148), (target37, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target41, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove122), (target49, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target62, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove137), (target68, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target76, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove123), (target82, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target20, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove149), (target51, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target55, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove126), (target108, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target92, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove139), (target117, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target122, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove127), (target125, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove150), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove141), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove151), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex3 witnesses12 row12 = true := by
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

def row13 : WeightedRow := ⟨mkRat (-3343739) 67108864, #[(⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, -1), (⟨7, 7100, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 3, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 6, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 2, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

def pattern14 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row14 : WeightedRow := ⟨mkRat (3834643) 33554432, #[(⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, -1), (⟨7, 15276, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61112, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 9, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 48828, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 114490, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 61244, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122682, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 122746, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -2), (⟨7, 16316, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 7, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 8, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 9, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := [(target5, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target23, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove152), (target63, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target66, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove128), (target91, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target94, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove140), (target97, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove106), (target100, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove129), (target103, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove150), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove130), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove141), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove131), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target27, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove153), (target70, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target74, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove132), (target119, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target98, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove142), (target136, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target140, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove146), (target145, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target33, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove151), (target84, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target88, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove134), (target127, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target104, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove143), (target147, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target151, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove135), (target157, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex5 witnesses14 row14 = true := by
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

def pattern15 : Pattern :=
  replayPatternAt 4 ⟨2012, (0, 3), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (ReplayMin.Minimum6.minimum _ (by decide +kernel)) (by decide +kernel)

def row15 : WeightedRow := ⟨mkRat (-2554497) 67108864, #[(⟨6, 2012, 2, 4, #[0, 0, 0, 0, 0, 0]⟩, 1), (⟨6, 2012, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 7100, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 8124, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 15804, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 16316, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 0, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44405, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 44922, 1, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 112110, 1, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48820, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 59324, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61244, 2, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 61372, 3, 4, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 48828, 7, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114490, 8, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122682, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 4, 5, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 49084, 2, 11, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 114554, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 122746, 3, 15, #[0, 0, 0, 0, 0, 0, 0]⟩, -1), (⟨7, 128831, 8, 10, #[0, 0, 0, 0, 0, 0, 0]⟩, -1)]⟩

def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := [(target10, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove144), (target13, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove88), (target19, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove89), (target26, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove154), (target32, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove91), (target38, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove92), (target50, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove93), (target69, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove94), (target83, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove95), (target40, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove96), (target54, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove97), (target73, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove98), (target87, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove99), (target52, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove100), (target109, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove101), (target118, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove102), (target126, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove103), (target64, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove104), (target89, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove105), (target95, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove155), (target101, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove107), (target71, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove108), (target120, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove109), (target137, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove110), (target146, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove111), (target77, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove112), (target123, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove113), (target139, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove114), (target150, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove115), (target85, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove116), (target128, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove117), (target148, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove118), (target158, EN.Certificate.ReplayDegreeMaskMoves.Rows12864.maskMove119)]

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask02012.vertex0 witnesses15 row15 = true := by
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

end EN.Certificate.ReplayDegreeRows.Rows12944
