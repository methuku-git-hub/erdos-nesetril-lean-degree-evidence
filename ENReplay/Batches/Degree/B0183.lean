module
meta import ENReplay.DegreeTransfer.Literal
public import ENReplay.DegreeTransfer.VerifiedPattern
public import ENReplay.DegreeTransfer.ReusableChecks
public import EN.Certificate.ReplayDegreePattern
public import EN.Certificate.ReplayObjectiveWitness
public import EN.Certificate.ReplayVerifiedTerms
public import EN.Certificate.ReplayCompactTargets
public import EN.Certificate.ReplayDegreeMasks
public import EN.Certificate.ReplayMin.Minimum6
public import EN.Certificate.ReplayMin.Minimum7
public import EN.Certificate.ReplayCatalogueKeys.Size6Part012
public import EN.Certificate.ReplayDegreeMaskMoves.Rows11712
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881
public import ENReplay.Keys.P018
public import ENReplay.Keys.P032
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P038
public import ENReplay.Keys.P040
public import ENReplay.Keys.P042
public import ENReplay.Keys.P043
public import ENReplay.Keys.P046
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P052
public import ENReplay.Keys.P054
public import ENReplay.Keys.P055
public import ENReplay.Keys.P057
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import ENReplay.Keys.P063
public import ENReplay.Keys.P064
public import ENReplay.Keys.P066
public import ENReplay.Keys.P067
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883
public import ENReplay.Keys.P033
public import ENReplay.Keys.P041
public import ENReplay.Keys.P049
public import ENReplay.Keys.P065

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows11712

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (32275) 67108864, degreeTerms% "09567 1;09572 -1;18244 -1;20126 -1;20157 -1;21121 -1;27439 -1;28503 -1;31323 -1;31435 -1;24917 -1;28515 -1;28570 -1;31455 -1;32589 -1;37070 -1;38330 -1;38858 -1;27544 -1;31633 -1;29099 -1;31746 -1;38276 -1;38373 -1;38896 -1;38990 -1;34949 -1;38380 -1;37299 -1;39009 -1;39135 -1;40947 -1;41062 -1;41114 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09572 B11712.0;18244 B11712.1;20126 B11712.2;20157 B11712.3;21121 B11712.4;27439 B11712.5;28503 B11712.6;31323 B11712.7;31435 B11712.8;24917 B11712.9;28515 B11712.10;28570 B11712.11;31455 B11712.12;32589 B11712.13;37070 B11712.14;38330 B11712.15;38858 B11712.16;27544 B11712.17;31633 B11712.18;29099 B11712.19;31746 B11712.20;38276 B11712.21;38373 B11712.22;38896 B11712.23;38990 B11712.24;34949 B11712.25;38380 B11712.26;37299 B11712.27;39009 B11712.28;39135 B11712.29;40947 B11712.30;41062 B11712.31;41114 B11712.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2741157) 33554432, degreeTerms% "09567 1;09571 -1;18619 -1;20151 -1;20157 -1;21121 -1;28273 -1;28563 -1;31323 -1;31435 -1;28262 -1;31334 -1;28570 -1;31455 -1;38244 -1;38316 -1;38330 -1;38858 -1;27295 -1;29105 -1;29099 -1;31746 -1;37216 -1;37283 -1;38896 -1;38990 -1;37213 -1;38892 -1;37299 -1;39009 -1;40985 -1;41054 -1;41062 -1;41114 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09571 B11712.0;18619 B11712.33;20151 B11712.34;20157 B11712.3;21121 B11712.4;28273 B11712.35;28563 B11712.36;31323 B11712.7;31435 B11712.8;28262 B11712.37;31334 B11712.38;28570 B11712.11;31455 B11712.12;38244 B11712.39;38316 B11712.40;38330 B11712.15;38858 B11712.16;27295 B11712.41;29105 B11712.42;29099 B11712.19;31746 B11712.20;37216 B11712.43;37283 B11712.44;38896 B11712.23;38990 B11712.24;37213 B11712.45;38892 B11712.46;37299 B11712.27;39009 B11712.28;40985 B11712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 2 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1873659) 67108864, degreeTerms% "09567 1;09570 -1;22167 -1;24902 -1;27439 -1;28503 -1;28273 -1;28563 -1;31323 -1;31435 -1;23649 -1;32616 -1;32589 -1;37070 -1;38244 -1;38316 -1;38330 -1;38858 -1;28473 -1;34939 -1;38276 -1;38373 -1;37216 -1;37283 -1;38896 -1;38990 -1;33307 -1;39155 -1;39135 -1;40947 -1;40985 -1;41054 -1;41062 -1;41114 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09570 B11712.0;22167 B11712.49;24902 B11712.50;27439 B11712.5;28503 B11712.6;28273 B11712.35;28563 B11712.36;31323 B11712.7;31435 B11712.8;23649 B11712.51;32616 B11712.52;32589 B11712.13;37070 B11712.14;38244 B11712.39;38316 B11712.40;38330 B11712.15;38858 B11712.16;28473 B11712.53;34939 B11712.54;38276 B11712.21;38373 B11712.22;37216 B11712.43;37283 B11712.44;38896 B11712.23;38990 B11712.24;33307 B11712.55;39155 B11712.56;39135 B11712.29;40947 B11712.30;40985 B11712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2520525) 33554432, degreeTerms% "09567 1;09569 -1;22146 -1;27423 -1;24917 -1;28515 -1;28262 -1;31334 -1;28570 -1;31455 -1;23649 -1;32616 -1;32589 -1;37070 -1;38244 -1;38316 -1;38330 -1;38858 -1;28434 -1;38258 -1;34949 -1;38380 -1;37213 -1;38892 -1;37299 -1;39009 -1;33307 -1;39155 -1;39135 -1;40947 -1;40985 -1;41054 -1;41062 -1;41114 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09569 B11712.0;22146 B11712.57;27423 B11712.58;24917 B11712.9;28515 B11712.10;28262 B11712.37;31334 B11712.38;28570 B11712.11;31455 B11712.12;23649 B11712.51;32616 B11712.52;32589 B11712.13;37070 B11712.14;38244 B11712.39;38316 B11712.40;38330 B11712.15;38858 B11712.16;28434 B11712.59;38258 B11712.60;34949 B11712.25;38380 B11712.26;37213 B11712.45;38892 B11712.46;37299 B11712.27;39009 B11712.28;33307 B11712.55;39155 B11712.56;39135 B11712.29;40947 B11712.30;40985 B11712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 4), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09567 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6465995) 67108864, degreeTerms% "09567 1;09568 -1;25636 -1;27536 -1;27544 -1;31633 -1;27295 -1;29105 -1;29099 -1;31746 -1;28473 -1;34939 -1;38276 -1;38373 -1;37216 -1;37283 -1;38896 -1;38990 -1;28434 -1;38258 -1;34949 -1;38380 -1;37213 -1;38892 -1;37299 -1;39009 -1;33307 -1;39155 -1;39135 -1;40947 -1;40985 -1;41054 -1;41062 -1;41114 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09568 B11712.0;25636 B11712.61;27536 B11712.62;27544 B11712.17;31633 B11712.18;27295 B11712.41;29105 B11712.42;29099 B11712.19;31746 B11712.20;28473 B11712.53;34939 B11712.54;38276 B11712.21;38373 B11712.22;37216 B11712.43;37283 B11712.44;38896 B11712.23;38990 B11712.24;28434 B11712.59;38258 B11712.60;34949 B11712.25;38380 B11712.26;37213 B11712.45;38892 B11712.46;37299 B11712.27;39009 B11712.28;33307 B11712.55;39155 B11712.56;39135 B11712.29;40947 B11712.30;40985 B11712.47;41054 B11712.48;41062 B11712.31;41114 B11712.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 5 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-455307) 67108864, degreeTerms% "09574 1;09580 -1;18231 -1;20127 -1;20142 -1;21122 -1;24903 -1;28505 -1;28552 -1;31437 -1;27428 -1;28523 -1;31338 -1;31458 -1;32636 -1;37079 -1;38317 -1;38859 -1;27510 -1;31639 -1;29116 -1;31760 -1;34927 -1;38364 -1;37271 -1;38977 -1;38283 -1;38393 -1;38905 -1;39031 -1;39174 -1;40948 -1;41055 -1;41115 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09580 B11712.0;18231 B11712.63;20127 B11712.2;20142 B11712.34;21122 B11712.4;24903 B11712.50;28505 B11712.6;28552 B11712.36;31437 B11712.8;27428 B11712.58;28523 B11712.10;31338 B11712.38;31458 B11712.12;32636 B11712.52;37079 B11712.14;38317 B11712.40;38859 B11712.16;27510 B11712.62;31639 B11712.64;29116 B11712.42;31760 B11712.65;34927 B11712.54;38364 B11712.22;37271 B11712.44;38977 B11712.24;38283 B11712.60;38393 B11712.26;38905 B11712.46;39031 B11712.28;39174 B11712.56;40948 B11712.30;41055 B11712.48;41115 B11712.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (240099) 16777216, degreeTerms% "09574 1;09579 -1;18246 -1;20127 -1;20165 -1;21122 -1;27440 -1;28505 -1;31325 -1;31437 -1;24928 -1;28523 -1;28585 -1;31458 -1;32641 -1;37079 -1;38332 -1;38859 -1;27549 -1;31639 -1;29131 -1;31760 -1;38266 -1;38364 -1;38886 -1;38977 -1;34957 -1;38393 -1;37315 -1;39031 -1;39188 -1;40948 -1;41064 -1;41115 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09579 B11712.0;18246 B11712.1;20127 B11712.2;20165 B11712.3;21122 B11712.4;27440 B11712.5;28505 B11712.6;31325 B11712.7;31437 B11712.8;24928 B11712.9;28523 B11712.10;28585 B11712.11;31458 B11712.12;32641 B11712.13;37079 B11712.14;38332 B11712.15;38859 B11712.16;27549 B11712.17;31639 B11712.64;29131 B11712.19;31760 B11712.65;38266 B11712.21;38364 B11712.22;38886 B11712.23;38977 B11712.24;34957 B11712.25;38393 B11712.26;37315 B11712.27;39031 B11712.28;39188 B11712.29;40948 B11712.30;41064 B11712.31;41115 B11712.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (165015) 33554432, degreeTerms% "09574 1;09578 -1;18627 -1;20142 -1;20165 -1;21122 -1;28265 -1;28552 -1;31325 -1;31437 -1;28279 -1;31338 -1;28585 -1;31458 -1;38245 -1;38317 -1;38332 -1;38859 -1;27296 -1;29116 -1;29131 -1;31760 -1;37205 -1;37271 -1;38886 -1;38977 -1;37220 -1;38905 -1;37315 -1;39031 -1;40986 -1;41055 -1;41064 -1;41115 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09578 B11712.0;18627 B11712.66;20142 B11712.34;20165 B11712.3;21122 B11712.4;28265 B11712.35;28552 B11712.36;31325 B11712.7;31437 B11712.8;28279 B11712.67;31338 B11712.38;28585 B11712.11;31458 B11712.12;38245 B11712.39;38317 B11712.40;38332 B11712.15;38859 B11712.16;27296 B11712.68;29116 B11712.42;29131 B11712.19;31760 B11712.65;37205 B11712.43;37271 B11712.44;38886 B11712.23;38977 B11712.24;37220 B11712.45;38905 B11712.46;37315 B11712.27;39031 B11712.28;40986 B11712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2142531) 67108864, degreeTerms% "09574 1;09577 -1;22178 -1;24903 -1;27440 -1;28505 -1;28265 -1;28552 -1;31325 -1;31437 -1;23664 -1;32636 -1;32641 -1;37079 -1;38245 -1;38317 -1;38332 -1;38859 -1;28457 -1;34927 -1;38266 -1;38364 -1;37205 -1;37271 -1;38886 -1;38977 -1;33329 -1;39174 -1;39188 -1;40948 -1;40986 -1;41055 -1;41064 -1;41115 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09577 B11712.0;22178 B11712.49;24903 B11712.50;27440 B11712.5;28505 B11712.6;28265 B11712.35;28552 B11712.36;31325 B11712.7;31437 B11712.8;23664 B11712.69;32636 B11712.52;32641 B11712.13;37079 B11712.14;38245 B11712.39;38317 B11712.40;38332 B11712.15;38859 B11712.16;28457 B11712.53;34927 B11712.54;38266 B11712.21;38364 B11712.22;37205 B11712.43;37271 B11712.44;38886 B11712.23;38977 B11712.24;33329 B11712.70;39174 B11712.56;39188 B11712.29;40948 B11712.30;40986 B11712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-251851) 67108864, degreeTerms% "09574 1;09576 -1;22180 -1;27428 -1;24928 -1;28523 -1;28279 -1;31338 -1;28585 -1;31458 -1;23664 -1;32636 -1;32641 -1;37079 -1;38245 -1;38317 -1;38332 -1;38859 -1;28463 -1;38283 -1;34957 -1;38393 -1;37220 -1;38905 -1;37315 -1;39031 -1;33329 -1;39174 -1;39188 -1;40948 -1;40986 -1;41055 -1;41064 -1;41115 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09576 B11712.0;22180 B11712.57;27428 B11712.58;24928 B11712.9;28523 B11712.10;28279 B11712.67;31338 B11712.38;28585 B11712.11;31458 B11712.12;23664 B11712.69;32636 B11712.52;32641 B11712.13;37079 B11712.14;38245 B11712.39;38317 B11712.40;38332 B11712.15;38859 B11712.16;28463 B11712.59;38283 B11712.60;34957 B11712.25;38393 B11712.26;37220 B11712.45;38905 B11712.46;37315 B11712.27;39031 B11712.28;33329 B11712.70;39174 B11712.56;39188 B11712.29;40948 B11712.30;40986 B11712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09574 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-202007) 67108864, degreeTerms% "09574 1;09575 -1;25620 -1;27510 -1;27549 -1;31639 -1;27296 -1;29116 -1;29131 -1;31760 -1;28457 -1;34927 -1;38266 -1;38364 -1;37205 -1;37271 -1;38886 -1;38977 -1;28463 -1;38283 -1;34957 -1;38393 -1;37220 -1;38905 -1;37315 -1;39031 -1;33329 -1;39174 -1;39188 -1;40948 -1;40986 -1;41055 -1;41064 -1;41115 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09575 B11712.0;25620 B11712.71;27510 B11712.62;27549 B11712.17;31639 B11712.64;27296 B11712.68;29116 B11712.42;29131 B11712.19;31760 B11712.65;28457 B11712.53;34927 B11712.54;38266 B11712.21;38364 B11712.22;37205 B11712.43;37271 B11712.44;38886 B11712.23;38977 B11712.24;28463 B11712.59;38283 B11712.60;34957 B11712.25;38393 B11712.26;37220 B11712.45;38905 B11712.46;37315 B11712.27;39031 B11712.28;33329 B11712.70;39174 B11712.56;39188 B11712.29;40948 B11712.30;40986 B11712.47;41055 B11712.48;41064 B11712.31;41115 B11712.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-2414003) 67108864, degreeTerms% "09581 1;09585 -1;18234 -1;20129 -1;20147 -1;21123 -1;24908 -1;28508 -2;28558 -1;31440 -2;27433 -1;31327 -1;32638 -1;37080 -1;38319 -1;38860 -1;27516 -1;31642 -1;29119 -1;31762 -1;34932 -1;38370 -2;37279 -1;38986 -2;38271 -1;38894 -1;39178 -1;40949 -1;41057 -1;41116 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09585 B11712.72;18234 B11712.63;20129 B11712.2;20147 B11712.34;21123 B11712.4;24908 B11712.50;28508 B11712.6;28558 B11712.36;31440 B11712.8;27433 B11712.58;28508 B11712.10;31327 B11712.38;31440 B11712.12;32638 B11712.52;37080 B11712.14;38319 B11712.40;38860 B11712.16;27516 B11712.62;31642 B11712.64;29119 B11712.42;31762 B11712.65;34932 B11712.54;38370 B11712.22;37279 B11712.44;38986 B11712.24;38271 B11712.73;38370 B11712.26;38894 B11712.74;38986 B11712.28;39178 B11712.56;40949 B11712.30;41057 B11712.48;41116 B11712.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2414003) 67108864, degreeTerms% "09581 1;09585 -1;18234 -1;20129 -1;20147 -1;21123 -1;27433 -1;28508 -2;31327 -1;31440 -2;24908 -1;28558 -1;32638 -1;37080 -1;38319 -1;38860 -1;27516 -1;31642 -1;29119 -1;31762 -1;38271 -1;38370 -2;38894 -1;38986 -2;34932 -1;37279 -1;39178 -1;40949 -1;41057 -1;41116 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09585 B11712.72;18234 B11712.63;20129 B11712.2;20147 B11712.34;21123 B11712.4;24908 B11712.50;28508 B11712.6;28558 B11712.36;31440 B11712.8;27433 B11712.58;28508 B11712.10;31327 B11712.38;31440 B11712.12;32638 B11712.52;37080 B11712.14;38319 B11712.40;38860 B11712.16;27516 B11712.62;31642 B11712.64;29119 B11712.42;31762 B11712.65;34932 B11712.54;38370 B11712.22;37279 B11712.44;38986 B11712.24;38271 B11712.73;38370 B11712.26;38894 B11712.74;38986 B11712.28;39178 B11712.56;40949 B11712.30;41057 B11712.48;41116 B11712.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6473401) 67108864, degreeTerms% "09581 1;09584 -1;18629 -1;20147 -2;21123 -1;28270 -2;28558 -2;31327 -2;31440 -2;38246 -1;38319 -2;38860 -1;27297 -1;29119 -2;31762 -1;37214 -2;37279 -2;38894 -2;38986 -2;40987 -1;41057 -2;41116 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09584 B11712.0;18629 B11712.66;20147 B11712.34;20147 B11712.3;21123 B11712.4;28270 B11712.35;28558 B11712.36;31327 B11712.7;31440 B11712.8;28270 B11712.67;31327 B11712.38;28558 B11712.11;31440 B11712.12;38246 B11712.39;38319 B11712.40;38319 B11712.15;38860 B11712.16;27297 B11712.75;29119 B11712.42;29119 B11712.19;31762 B11712.65;37214 B11712.43;37279 B11712.44;38894 B11712.23;38986 B11712.24;37214 B11712.76;38894 B11712.74;37279 B11712.27;38986 B11712.28;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2059811) 33554432, degreeTerms% "09581 1;09583 -1;22179 -1;24908 -1;27433 -1;28508 -1;28270 -1;28558 -1;31327 -1;31440 -1;23665 -1;32638 -2;37080 -1;38246 -1;38319 -2;38860 -1;28458 -1;34932 -1;38271 -1;38370 -1;37214 -1;37279 -1;38894 -1;38986 -1;33330 -1;39178 -2;40949 -1;40987 -1;41057 -2;41116 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09583 B11712.72;22179 B11712.49;24908 B11712.50;27433 B11712.77;28508 B11712.6;28270 B11712.35;28558 B11712.36;31327 B11712.7;31440 B11712.8;23665 B11712.69;32638 B11712.52;32638 B11712.13;37080 B11712.14;38246 B11712.39;38319 B11712.40;38319 B11712.15;38860 B11712.16;28458 B11712.53;34932 B11712.54;38271 B11712.21;38370 B11712.22;37214 B11712.43;37279 B11712.44;38894 B11712.23;38986 B11712.24;33330 B11712.70;39178 B11712.56;39178 B11712.29;40949 B11712.30;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2059811) 33554432, degreeTerms% "09581 1;09583 -1;22179 -1;27433 -1;24908 -1;28508 -1;28270 -1;31327 -1;28558 -1;31440 -1;23665 -1;32638 -2;37080 -1;38246 -1;38319 -2;38860 -1;28458 -1;38271 -1;34932 -1;38370 -1;37214 -1;38894 -1;37279 -1;38986 -1;33330 -1;39178 -2;40949 -1;40987 -1;41057 -2;41116 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09583 B11712.72;22179 B11712.49;24908 B11712.50;27433 B11712.77;28508 B11712.6;28270 B11712.35;28558 B11712.36;31327 B11712.7;31440 B11712.8;23665 B11712.69;32638 B11712.52;32638 B11712.13;37080 B11712.14;38246 B11712.39;38319 B11712.40;38319 B11712.15;38860 B11712.16;28458 B11712.53;34932 B11712.54;38271 B11712.21;38370 B11712.22;37214 B11712.43;37279 B11712.44;38894 B11712.23;38986 B11712.24;33330 B11712.70;39178 B11712.56;39178 B11712.29;40949 B11712.30;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 3 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows11712
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11728

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (1, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09581 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-9917655) 67108864, degreeTerms% "09581 1;09582 -1;25621 -1;27516 -2;31642 -1;27297 -1;29119 -2;31762 -1;28458 -2;34932 -2;38271 -2;38370 -2;37214 -2;37279 -2;38894 -2;38986 -2;33330 -1;39178 -2;40949 -1;40987 -1;41057 -2;41116 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09582 B11712.0;25621 B11712.71;27516 B11712.62;27516 B11712.17;31642 B11712.64;27297 B11712.75;29119 B11712.42;29119 B11712.19;31762 B11712.65;28458 B11712.53;34932 B11712.54;38271 B11712.21;38370 B11712.22;37214 B11712.43;37279 B11712.44;38894 B11712.23;38986 B11712.24;28458 B11712.59;38271 B11712.73;34932 B11712.25;38370 B11712.26;37214 B11712.76;38894 B11712.74;37279 B11712.27;38986 B11712.28;33330 B11712.70;39178 B11712.56;39178 B11712.29;40949 B11712.30;40987 B11712.47;41057 B11712.48;41057 B11712.31;41116 B11712.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-7802781) 67108864, degreeTerms% "09586 1;09592 -1;18235 -1;20131 -1;20144 -1;21125 -1;24906 -1;28509 -1;28554 -1;31442 -1;27434 -1;28525 -1;31340 -1;31461 -1;32611 -1;37082 -1;38323 -1;38864 -1;27514 -1;31630 -1;29095 -1;31742 -1;34930 -1;38366 -1;37274 -1;38980 -1;38281 -1;38385 -1;38898 -1;39016 -1;39148 -1;40950 -1;41058 -1;41117 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09592 B11712.0;18235 B11712.63;20131 B11712.2;20144 B11712.34;21125 B11712.4;24906 B11712.50;28509 B11712.6;28554 B11712.36;31442 B11712.8;27434 B11712.58;28525 B11712.10;31340 B11712.38;31461 B11712.12;32611 B11712.52;37082 B11712.14;38323 B11712.40;38864 B11712.16;27514 B11712.62;31630 B11712.64;29095 B11712.42;31742 B11712.65;34930 B11712.54;38366 B11712.22;37274 B11712.44;38980 B11712.24;38281 B11712.60;38385 B11712.26;38898 B11712.46;39016 B11712.28;39148 B11712.56;40950 B11712.30;41058 B11712.48;41117 B11712.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-4589369) 33554432, degreeTerms% "09586 1;09591 -1;18248 -1;20131 -1;20162 -1;21125 -1;27438 -1;28509 -1;31328 -1;31442 -1;24929 -1;28525 -1;28580 -1;31461 -1;32631 -1;37082 -1;38337 -1;38864 -1;27546 -1;31630 -1;29106 -1;31742 -1;38268 -1;38366 -1;38888 -1;38980 -1;34959 -1;38385 -1;37305 -1;39016 -1;39173 -1;40950 -1;41066 -1;41117 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09591 B11712.0;18248 B11712.1;20131 B11712.2;20162 B11712.3;21125 B11712.4;27438 B11712.77;28509 B11712.6;31328 B11712.7;31442 B11712.8;24929 B11712.9;28525 B11712.10;28580 B11712.11;31461 B11712.12;32631 B11712.13;37082 B11712.14;38337 B11712.15;38864 B11712.16;27546 B11712.17;31630 B11712.64;29106 B11712.19;31742 B11712.65;38268 B11712.21;38366 B11712.22;38888 B11712.23;38980 B11712.24;34959 B11712.25;38385 B11712.26;37305 B11712.27;39016 B11712.28;39173 B11712.29;40950 B11712.30;41066 B11712.31;41117 B11712.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-9354385) 33554432, degreeTerms% "09586 1;09590 -1;18616 -1;20144 -1;20162 -1;21125 -1;28260 -1;28554 -1;31328 -1;31442 -1;28276 -1;31340 -1;28580 -1;31461 -1;38248 -1;38323 -1;38337 -1;38864 -1;27292 -1;29095 -1;29106 -1;31742 -1;37208 -1;37274 -1;38888 -1;38980 -1;37217 -1;38898 -1;37305 -1;39016 -1;40988 -1;41058 -1;41066 -1;41117 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09590 B11712.0;18616 B11712.66;20144 B11712.34;20162 B11712.3;21125 B11712.4;28260 B11712.78;28554 B11712.36;31328 B11712.7;31442 B11712.8;28276 B11712.37;31340 B11712.38;28580 B11712.11;31461 B11712.12;38248 B11712.39;38323 B11712.40;38337 B11712.15;38864 B11712.16;27292 B11712.68;29095 B11712.42;29106 B11712.19;31742 B11712.65;37208 B11712.43;37274 B11712.44;38888 B11712.23;38980 B11712.24;37217 B11712.45;38898 B11712.46;37305 B11712.27;39016 B11712.28;40988 B11712.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-6427389) 67108864, degreeTerms% "09586 1;09589 -1;22158 -1;24906 -1;27438 -1;28509 -1;28260 -1;28554 -1;31328 -1;31442 -1;23660 -1;32611 -1;32631 -1;37082 -1;38248 -1;38323 -1;38337 -1;38864 -1;28444 -1;34930 -1;38268 -1;38366 -1;37208 -1;37274 -1;38888 -1;38980 -1;33325 -1;39148 -1;39173 -1;40950 -1;40988 -1;41058 -1;41066 -1;41117 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09589 B11712.0;22158 B11712.49;24906 B11712.50;27438 B11712.77;28509 B11712.6;28260 B11712.78;28554 B11712.36;31328 B11712.7;31442 B11712.8;23660 B11712.69;32611 B11712.52;32631 B11712.13;37082 B11712.14;38248 B11712.39;38323 B11712.40;38337 B11712.15;38864 B11712.16;28444 B11712.53;34930 B11712.54;38268 B11712.21;38366 B11712.22;37208 B11712.43;37274 B11712.44;38888 B11712.23;38980 B11712.24;33325 B11712.70;39148 B11712.56;39173 B11712.29;40950 B11712.30;40988 B11712.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 3 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-2913975) 16777216, degreeTerms% "09586 1;09588 -1;22174 -1;27434 -1;24929 -1;28525 -1;28276 -1;31340 -1;28580 -1;31461 -1;23660 -1;32611 -1;32631 -1;37082 -1;38248 -1;38323 -1;38337 -1;38864 -1;28466 -1;38281 -1;34959 -1;38385 -1;37217 -1;38898 -1;37305 -1;39016 -1;33325 -1;39148 -1;39173 -1;40950 -1;40988 -1;41058 -1;41066 -1;41117 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09588 B11712.0;22174 B11712.57;27434 B11712.58;24929 B11712.9;28525 B11712.10;28276 B11712.37;31340 B11712.38;28580 B11712.11;31461 B11712.12;23660 B11712.69;32611 B11712.52;32631 B11712.13;37082 B11712.14;38248 B11712.39;38323 B11712.40;38337 B11712.15;38864 B11712.16;28466 B11712.59;38281 B11712.60;34959 B11712.25;38385 B11712.26;37217 B11712.45;38898 B11712.46;37305 B11712.27;39016 B11712.28;33325 B11712.70;39148 B11712.56;39173 B11712.29;40950 B11712.30;40988 B11712.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09586 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-12994671) 67108864, degreeTerms% "09586 1;09587 -1;25623 -1;27514 -1;27546 -1;31630 -1;27292 -1;29095 -1;29106 -1;31742 -1;28444 -1;34930 -1;38268 -1;38366 -1;37208 -1;37274 -1;38888 -1;38980 -1;28466 -1;38281 -1;34959 -1;38385 -1;37217 -1;38898 -1;37305 -1;39016 -1;33325 -1;39148 -1;39173 -1;40950 -1;40988 -1;41058 -1;41066 -1;41117 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09587 B11712.0;25623 B11712.71;27514 B11712.62;27546 B11712.17;31630 B11712.64;27292 B11712.68;29095 B11712.42;29106 B11712.19;31742 B11712.65;28444 B11712.53;34930 B11712.54;38268 B11712.21;38366 B11712.22;37208 B11712.43;37274 B11712.44;38888 B11712.23;38980 B11712.24;28466 B11712.59;38281 B11712.60;34959 B11712.25;38385 B11712.26;37217 B11712.45;38898 B11712.46;37305 B11712.27;39016 B11712.28;33325 B11712.70;39148 B11712.56;39173 B11712.29;40950 B11712.30;40988 B11712.47;41058 B11712.48;41066 B11712.31;41117 B11712.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 5 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (711251) 67108864, degreeTerms% "09593 1;09599 -1;18236 -1;20132 -1;20145 -1;21126 -1;24909 -1;28510 -1;28556 -1;31443 -1;27430 -1;28524 -1;31339 -1;31460 -1;32629 -1;37084 -1;38324 -1;38865 -1;27515 -1;31632 -1;29103 -1;31745 -1;34933 -1;38367 -1;37275 -1;38981 -1;38277 -1;38381 -1;38891 -1;39010 -1;39169 -1;40951 -1;41059 -1;41118 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09599 B11712.0;18236 B11712.63;20132 B11712.2;20145 B11712.34;21126 B11712.4;24909 B11712.50;28510 B11712.6;28556 B11712.36;31443 B11712.8;27430 B11712.58;28524 B11712.10;31339 B11712.38;31460 B11712.12;32629 B11712.52;37084 B11712.14;38324 B11712.40;38865 B11712.16;27515 B11712.62;31632 B11712.18;29103 B11712.42;31745 B11712.20;34933 B11712.54;38367 B11712.22;37275 B11712.44;38981 B11712.24;38277 B11712.60;38381 B11712.26;38891 B11712.46;39010 B11712.28;39169 B11712.56;40951 B11712.30;41059 B11712.48;41118 B11712.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2161471) 67108864, degreeTerms% "09593 1;09598 -1;18247 -1;20132 -1;20158 -1;21126 -1;27442 -1;28510 -1;31329 -1;31443 -1;24923 -1;28524 -1;28571 -1;31460 -1;32613 -1;37084 -1;38336 -1;38865 -1;27542 -1;31632 -1;29098 -1;31745 -1;38269 -1;38367 -1;38889 -1;38981 -1;34950 -1;38381 -1;37300 -1;39010 -1;39152 -1;40951 -1;41065 -1;41118 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09598 B11712.0;18247 B11712.1;20132 B11712.2;20158 B11712.3;21126 B11712.4;27442 B11712.5;28510 B11712.6;31329 B11712.7;31443 B11712.8;24923 B11712.9;28524 B11712.10;28571 B11712.11;31460 B11712.12;32613 B11712.13;37084 B11712.14;38336 B11712.15;38865 B11712.16;27542 B11712.17;31632 B11712.18;29098 B11712.19;31745 B11712.20;38269 B11712.21;38367 B11712.22;38889 B11712.23;38981 B11712.24;34950 B11712.25;38381 B11712.26;37300 B11712.27;39010 B11712.28;39152 B11712.29;40951 B11712.30;41065 B11712.31;41118 B11712.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 1 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-2526005) 67108864, degreeTerms% "09593 1;09597 -1;18618 -1;20145 -1;20158 -1;21126 -1;28268 -1;28556 -1;31329 -1;31443 -1;28264 -1;31339 -1;28571 -1;31460 -1;38249 -1;38324 -1;38336 -1;38865 -1;27293 -1;29103 -1;29098 -1;31745 -1;37210 -1;37275 -1;38889 -1;38981 -1;37211 -1;38891 -1;37300 -1;39010 -1;40989 -1;41059 -1;41065 -1;41118 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09597 B11712.0;18618 B11712.33;20145 B11712.34;20158 B11712.3;21126 B11712.4;28268 B11712.35;28556 B11712.36;31329 B11712.7;31443 B11712.8;28264 B11712.37;31339 B11712.38;28571 B11712.11;31460 B11712.12;38249 B11712.39;38324 B11712.40;38336 B11712.15;38865 B11712.16;27293 B11712.41;29103 B11712.42;29098 B11712.19;31745 B11712.20;37210 B11712.43;37275 B11712.44;38889 B11712.23;38981 B11712.24;37211 B11712.45;38891 B11712.46;37300 B11712.27;39010 B11712.28;40989 B11712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-2755537) 67108864, degreeTerms% "09593 1;09596 -1;22173 -1;24909 -1;27442 -1;28510 -1;28268 -1;28556 -1;31329 -1;31443 -1;23661 -1;32629 -1;32613 -1;37084 -1;38249 -1;38324 -1;38336 -1;38865 -1;28461 -1;34933 -1;38269 -1;38367 -1;37210 -1;37275 -1;38889 -1;38981 -1;33326 -1;39169 -1;39152 -1;40951 -1;40989 -1;41059 -1;41065 -1;41118 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09596 B11712.0;22173 B11712.49;24909 B11712.50;27442 B11712.5;28510 B11712.6;28268 B11712.35;28556 B11712.36;31329 B11712.7;31443 B11712.8;23661 B11712.51;32629 B11712.52;32613 B11712.13;37084 B11712.14;38249 B11712.39;38324 B11712.40;38336 B11712.15;38865 B11712.16;28461 B11712.53;34933 B11712.54;38269 B11712.21;38367 B11712.22;37210 B11712.43;37275 B11712.44;38889 B11712.23;38981 B11712.24;33326 B11712.55;39169 B11712.56;39152 B11712.29;40951 B11712.30;40989 B11712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 3 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (427747) 67108864, degreeTerms% "09593 1;09595 -1;22159 -1;27430 -1;24923 -1;28524 -1;28264 -1;31339 -1;28571 -1;31460 -1;23661 -1;32629 -1;32613 -1;37084 -1;38249 -1;38324 -1;38336 -1;38865 -1;28445 -1;38277 -1;34950 -1;38381 -1;37211 -1;38891 -1;37300 -1;39010 -1;33326 -1;39169 -1;39152 -1;40951 -1;40989 -1;41059 -1;41065 -1;41118 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09595 B11712.0;22159 B11712.57;27430 B11712.58;24923 B11712.9;28524 B11712.10;28264 B11712.37;31339 B11712.38;28571 B11712.11;31460 B11712.12;23661 B11712.51;32629 B11712.52;32613 B11712.13;37084 B11712.14;38249 B11712.39;38324 B11712.40;38336 B11712.15;38865 B11712.16;28445 B11712.59;38277 B11712.60;34950 B11712.25;38381 B11712.26;37211 B11712.45;38891 B11712.46;37300 B11712.27;39010 B11712.28;33326 B11712.55;39169 B11712.56;39152 B11712.29;40951 B11712.30;40989 B11712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 4 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (0, 5), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09593 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-2872063) 67108864, degreeTerms% "09593 1;09594 -1;25624 -1;27515 -1;27542 -1;31632 -1;27293 -1;29103 -1;29098 -1;31745 -1;28461 -1;34933 -1;38269 -1;38367 -1;37210 -1;37275 -1;38889 -1;38981 -1;28445 -1;38277 -1;34950 -1;38381 -1;37211 -1;38891 -1;37300 -1;39010 -1;33326 -1;39169 -1;39152 -1;40951 -1;40989 -1;41059 -1;41065 -1;41118 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09594 B11712.0;25624 B11712.71;27515 B11712.62;27542 B11712.17;31632 B11712.18;27293 B11712.41;29103 B11712.42;29098 B11712.19;31745 B11712.20;28461 B11712.53;34933 B11712.54;38269 B11712.21;38367 B11712.22;37210 B11712.43;37275 B11712.44;38889 B11712.23;38981 B11712.24;28445 B11712.59;38277 B11712.60;34950 B11712.25;38381 B11712.26;37211 B11712.45;38891 B11712.46;37300 B11712.27;39010 B11712.28;33326 B11712.55;39169 B11712.56;39152 B11712.29;40951 B11712.30;40989 B11712.47;41059 B11712.48;41065 B11712.31;41118 B11712.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 5 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (316119) 33554432, degreeTerms% "09600 1;09606 -1;18249 -1;20133 -1;20155 -1;21129 -1;24921 -1;28527 -1;28567 -1;31467 -1;27443 -1;28530 -1;31346 -1;31470 -1;32606 -1;37089 -1;38350 -1;38873 -1;27540 -1;31627 -1;29092 -1;31738 -1;34948 -1;38377 -1;37295 -1;39004 -1;38280 -1;38382 -1;38895 -1;39011 -1;39144 -1;40952 -1;41067 -1;41119 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09606 B11712.0;18249 B11712.63;20133 B11712.2;20155 B11712.34;21129 B11712.4;24921 B11712.50;28527 B11712.6;28567 B11712.36;31467 B11712.8;27443 B11712.79;28530 B11712.10;31346 B11712.38;31470 B11712.12;32606 B11712.52;37089 B11712.14;38350 B11712.40;38873 B11712.16;27540 B11712.62;31627 B11712.64;29092 B11712.42;31738 B11712.65;34948 B11712.54;38377 B11712.22;37295 B11712.44;39004 B11712.24;38280 B11712.73;38382 B11712.26;38895 B11712.46;39011 B11712.28;39144 B11712.56;40952 B11712.30;41067 B11712.48;41119 B11712.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (4467871) 67108864, degreeTerms% "09600 1;09605 -1;18251 -1;20133 -1;20159 -1;21129 -1;27435 -1;28527 -1;31342 -1;31467 -1;24930 -1;28530 -1;28578 -1;31470 -1;32627 -1;37089 -1;38352 -1;38873 -1;27545 -1;31627 -1;29101 -1;31738 -1;38274 -1;38377 -1;38886 -1;39004 -1;34960 -1;38382 -1;37301 -1;39011 -1;39168 -1;40952 -1;41069 -1;41119 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09605 B11712.0;18251 B11712.1;20133 B11712.2;20159 B11712.3;21129 B11712.4;27435 B11712.77;28527 B11712.6;31342 B11712.7;31467 B11712.8;24930 B11712.9;28530 B11712.10;28578 B11712.11;31470 B11712.12;32627 B11712.13;37089 B11712.14;38352 B11712.15;38873 B11712.16;27545 B11712.17;31627 B11712.64;29101 B11712.19;31738 B11712.65;38274 B11712.80;38377 B11712.22;38886 B11712.81;39004 B11712.24;34960 B11712.25;38382 B11712.26;37301 B11712.27;39011 B11712.28;39168 B11712.29;40952 B11712.30;41069 B11712.31;41119 B11712.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-2913595) 67108864, degreeTerms% "09600 1;09604 -1;18612 -1;20155 -1;20159 -1;21129 -1;28256 -1;28567 -1;31342 -1;31467 -1;28272 -1;31346 -1;28578 -1;31470 -1;38252 -1;38350 -1;38352 -1;38873 -1;27290 -1;29092 -1;29101 -1;31738 -1;37205 -1;37295 -1;38886 -1;39004 -1;37215 -1;38895 -1;37301 -1;39011 -1;40990 -1;41067 -1;41069 -1;41119 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09604 B11712.0;18612 B11712.66;20155 B11712.34;20159 B11712.3;21129 B11712.4;28256 B11712.78;28567 B11712.36;31342 B11712.7;31467 B11712.8;28272 B11712.37;31346 B11712.38;28578 B11712.11;31470 B11712.12;38252 B11712.39;38350 B11712.40;38352 B11712.15;38873 B11712.16;27290 B11712.68;29092 B11712.42;29101 B11712.19;31738 B11712.65;37205 B11712.82;37295 B11712.44;38886 B11712.81;39004 B11712.24;37215 B11712.45;38895 B11712.46;37301 B11712.27;39011 B11712.28;40990 B11712.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 2 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows11728
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11744

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (750409) 16777216, degreeTerms% "09600 1;09603 -1;22153 -1;24921 -1;27435 -1;28527 -1;28256 -1;28567 -1;31342 -1;31467 -1;23655 -1;32606 -1;32627 -1;37089 -1;38252 -1;38350 -1;38352 -1;38873 -1;28442 -1;34948 -1;38274 -1;38377 -1;37205 -1;37295 -1;38886 -1;39004 -1;33323 -1;39144 -1;39168 -1;40952 -1;40990 -1;41067 -1;41069 -1;41119 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09603 B11712.0;22153 B11712.49;24921 B11712.50;27435 B11712.77;28527 B11712.6;28256 B11712.78;28567 B11712.36;31342 B11712.7;31467 B11712.8;23655 B11712.69;32606 B11712.52;32627 B11712.13;37089 B11712.14;38252 B11712.39;38350 B11712.40;38352 B11712.15;38873 B11712.16;28442 B11712.53;34948 B11712.54;38274 B11712.80;38377 B11712.22;37205 B11712.82;37295 B11712.44;38886 B11712.81;39004 B11712.24;33323 B11712.70;39144 B11712.56;39168 B11712.29;40952 B11712.30;40990 B11712.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-1679837) 67108864, degreeTerms% "09600 1;09602 -1;22171 -1;27443 -1;24930 -1;28530 -1;28272 -1;31346 -1;28578 -1;31470 -1;23655 -1;32606 -1;32627 -1;37089 -1;38252 -1;38350 -1;38352 -1;38873 -1;28475 -1;38280 -1;34960 -1;38382 -1;37215 -1;38895 -1;37301 -1;39011 -1;33323 -1;39144 -1;39168 -1;40952 -1;40990 -1;41067 -1;41069 -1;41119 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09602 B11712.0;22171 B11712.57;27443 B11712.79;24930 B11712.9;28530 B11712.10;28272 B11712.37;31346 B11712.38;28578 B11712.11;31470 B11712.12;23655 B11712.69;32606 B11712.52;32627 B11712.13;37089 B11712.14;38252 B11712.39;38350 B11712.40;38352 B11712.15;38873 B11712.16;28475 B11712.59;38280 B11712.73;34960 B11712.25;38382 B11712.26;37215 B11712.45;38895 B11712.46;37301 B11712.27;39011 B11712.28;33323 B11712.70;39144 B11712.56;39168 B11712.29;40952 B11712.30;40990 B11712.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex4 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 4 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09600 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-3485209) 33554432, degreeTerms% "09600 1;09601 -1;25632 -1;27540 -1;27545 -1;31627 -1;27290 -1;29092 -1;29101 -1;31738 -1;28442 -1;34948 -1;38274 -1;38377 -1;37205 -1;37295 -1;38886 -1;39004 -1;28475 -1;38280 -1;34960 -1;38382 -1;37215 -1;38895 -1;37301 -1;39011 -1;33323 -1;39144 -1;39168 -1;40952 -1;40990 -1;41067 -1;41069 -1;41119 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09601 B11712.0;25632 B11712.71;27540 B11712.62;27545 B11712.17;31627 B11712.64;27290 B11712.68;29092 B11712.42;29101 B11712.19;31738 B11712.65;28442 B11712.53;34948 B11712.54;38274 B11712.80;38377 B11712.22;37205 B11712.82;37295 B11712.44;38886 B11712.81;39004 B11712.24;28475 B11712.59;38280 B11712.73;34960 B11712.25;38382 B11712.26;37215 B11712.45;38895 B11712.46;37301 B11712.27;39011 B11712.28;33323 B11712.70;39144 B11712.56;39168 B11712.29;40952 B11712.30;40990 B11712.47;41067 B11712.48;41069 B11712.31;41119 B11712.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 5 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-2799009) 67108864, degreeTerms% "09607 1;09611 -1;18250 -1;20134 -1;20156 -1;21130 -1;24924 -1;28528 -2;28569 -1;31468 -2;27439 -1;31344 -1;32609 -1;37090 -1;38351 -1;38874 -1;27541 -1;31628 -1;29093 -1;31739 -1;34951 -1;38378 -2;37296 -1;39005 -2;38276 -1;38887 -1;39147 -1;40953 -1;41068 -1;41120 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09611 B11712.72;18250 B11712.63;20134 B11712.2;20156 B11712.34;21130 B11712.4;24924 B11712.50;28528 B11712.6;28569 B11712.36;31468 B11712.8;27439 B11712.58;28528 B11712.10;31344 B11712.38;31468 B11712.12;32609 B11712.52;37090 B11712.14;38351 B11712.40;38874 B11712.16;27541 B11712.62;31628 B11712.64;29093 B11712.42;31739 B11712.65;34951 B11712.54;38378 B11712.22;37296 B11712.44;39005 B11712.24;38276 B11712.60;38378 B11712.26;38887 B11712.46;39005 B11712.28;39147 B11712.56;40953 B11712.30;41068 B11712.48;41120 B11712.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 0 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-2799009) 67108864, degreeTerms% "09607 1;09611 -1;18250 -1;20134 -1;20156 -1;21130 -1;27439 -1;28528 -2;31344 -1;31468 -2;24924 -1;28569 -1;32609 -1;37090 -1;38351 -1;38874 -1;27541 -1;31628 -1;29093 -1;31739 -1;38276 -1;38378 -2;38887 -1;39005 -2;34951 -1;37296 -1;39147 -1;40953 -1;41068 -1;41120 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09611 B11712.72;18250 B11712.63;20134 B11712.2;20156 B11712.34;21130 B11712.4;24924 B11712.50;28528 B11712.6;28569 B11712.36;31468 B11712.8;27439 B11712.58;28528 B11712.10;31344 B11712.38;31468 B11712.12;32609 B11712.52;37090 B11712.14;38351 B11712.40;38874 B11712.16;27541 B11712.62;31628 B11712.64;29093 B11712.42;31739 B11712.65;34951 B11712.54;38378 B11712.22;37296 B11712.44;39005 B11712.24;38276 B11712.60;38378 B11712.26;38887 B11712.46;39005 B11712.28;39147 B11712.56;40953 B11712.30;41068 B11712.48;41120 B11712.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-14364699) 67108864, degreeTerms% "09607 1;09610 -1;18613 -1;20156 -2;21130 -1;28258 -2;28569 -2;31344 -2;31468 -2;38253 -1;38351 -2;38874 -1;27291 -1;29093 -2;31739 -1;37207 -2;37296 -2;38887 -2;39005 -2;40991 -1;41068 -2;41120 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09610 B11712.0;18613 B11712.66;20156 B11712.34;20156 B11712.3;21130 B11712.4;28258 B11712.78;28569 B11712.36;31344 B11712.7;31468 B11712.8;28258 B11712.37;31344 B11712.38;28569 B11712.11;31468 B11712.12;38253 B11712.39;38351 B11712.40;38351 B11712.15;38874 B11712.16;27291 B11712.75;29093 B11712.42;29093 B11712.19;31739 B11712.65;37207 B11712.82;37296 B11712.44;38887 B11712.81;39005 B11712.24;37207 B11712.45;38887 B11712.46;37296 B11712.27;39005 B11712.28;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex2 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 2 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2772605) 67108864, degreeTerms% "09607 1;09609 -1;22156 -1;24924 -1;27439 -1;28528 -1;28258 -1;28569 -1;31344 -1;31468 -1;23657 -1;32609 -2;37090 -1;38253 -1;38351 -2;38874 -1;28448 -1;34951 -1;38276 -1;38378 -1;37207 -1;37296 -1;38887 -1;39005 -1;33324 -1;39147 -2;40953 -1;40991 -1;41068 -2;41120 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09609 B11712.72;22156 B11712.49;24924 B11712.50;27439 B11712.77;28528 B11712.6;28258 B11712.78;28569 B11712.36;31344 B11712.7;31468 B11712.8;23657 B11712.69;32609 B11712.52;32609 B11712.13;37090 B11712.14;38253 B11712.39;38351 B11712.40;38351 B11712.15;38874 B11712.16;28448 B11712.53;34951 B11712.54;38276 B11712.80;38378 B11712.22;37207 B11712.82;37296 B11712.44;38887 B11712.81;39005 B11712.24;33324 B11712.70;39147 B11712.56;39147 B11712.29;40953 B11712.30;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-2772605) 67108864, degreeTerms% "09607 1;09609 -1;22156 -1;27439 -1;24924 -1;28528 -1;28258 -1;31344 -1;28569 -1;31468 -1;23657 -1;32609 -2;37090 -1;38253 -1;38351 -2;38874 -1;28448 -1;38276 -1;34951 -1;38378 -1;37207 -1;38887 -1;37296 -1;39005 -1;33324 -1;39147 -2;40953 -1;40991 -1;41068 -2;41120 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09609 B11712.72;22156 B11712.49;24924 B11712.50;27439 B11712.77;28528 B11712.6;28258 B11712.78;28569 B11712.36;31344 B11712.7;31468 B11712.8;23657 B11712.69;32609 B11712.52;32609 B11712.13;37090 B11712.14;38253 B11712.39;38351 B11712.40;38351 B11712.15;38874 B11712.16;28448 B11712.53;34951 B11712.54;38276 B11712.80;38378 B11712.22;37207 B11712.82;37296 B11712.44;38887 B11712.81;39005 B11712.24;33324 B11712.70;39147 B11712.56;39147 B11712.29;40953 B11712.30;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1881, (2, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09607 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-5133521) 67108864, degreeTerms% "09607 1;09608 -1;25633 -1;27541 -2;31628 -1;27291 -1;29093 -2;31739 -1;28448 -2;34951 -2;38276 -2;38378 -2;37207 -2;37296 -2;38887 -2;39005 -2;33324 -1;39147 -2;40953 -1;40991 -1;41068 -2;41120 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09608 B11712.0;25633 B11712.71;27541 B11712.62;27541 B11712.17;31628 B11712.64;27291 B11712.75;29093 B11712.42;29093 B11712.19;31739 B11712.65;28448 B11712.53;34951 B11712.54;38276 B11712.80;38378 B11712.22;37207 B11712.82;37296 B11712.44;38887 B11712.81;39005 B11712.24;28448 B11712.59;38276 B11712.60;34951 B11712.25;38378 B11712.26;37207 B11712.45;38887 B11712.46;37296 B11712.27;39005 B11712.28;33324 B11712.70;39147 B11712.56;39147 B11712.29;40953 B11712.30;40991 B11712.47;41068 B11712.48;41068 B11712.31;41120 B11712.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01881.vertex5 witnesses8 row8 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 5 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-587615) 67108864, degreeTerms% "09612 1;09618 -1;18252 -1;20166 -1;20174 -1;21131 -1;24986 -1;28588 -1;28599 -1;31473 -1;27555 -1;29137 -1;31650 -1;31769 -1;35053 -1;37316 -1;38395 -1;39032 -1;27574 -1;31674 -1;29175 -1;31811 -1;35066 -1;38404 -1;37339 -1;39057 -1;38796 -1;38954 -1;38996 -1;39824 -1;41166 -1;41319 -1;41327 -1;41441 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09618 B11712.83;18252 B11712.84;20166 B11712.85;20174 B11712.86;21131 B11712.87;24986 B11712.88;28588 B11712.89;28599 B11712.90;31473 B11712.91;27555 B11712.92;29137 B11712.93;31650 B11712.94;31769 B11712.95;35053 B11712.96;37316 B11712.97;38395 B11712.98;39032 B11712.99;27574 B11712.100;31674 B11712.101;29175 B11712.102;31811 B11712.103;35066 B11712.104;38404 B11712.105;37339 B11712.106;39057 B11712.107;38796 B11712.108;38954 B11712.109;38996 B11712.110;39824 B11712.111;41166 B11712.112;41319 B11712.113;41327 B11712.114;41441 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 0 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-432995) 8388608, degreeTerms% "09612 1;09617 -1;18633 -1;20166 -1;20414 -1;21131 -1;28281 -1;28588 -1;31349 -1;31473 -1;27302 -1;29137 -1;29203 -1;31769 -1;37225 -1;37316 -1;38911 -1;39032 -1;28322 -1;31674 -1;29241 -1;31811 -1;38298 -1;38404 -1;38918 -1;39057 -1;37250 -1;38954 -1;37545 -1;39824 -1;41228 -1;41319 -1;41384 -1;41441 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09617 B11712.83;18633 B11712.116;20166 B11712.85;20414 B11712.117;21131 B11712.87;28281 B11712.118;28588 B11712.89;31349 B11712.119;31473 B11712.91;27302 B11712.120;29137 B11712.93;29203 B11712.121;31769 B11712.95;37225 B11712.122;37316 B11712.97;38911 B11712.123;39032 B11712.99;28322 B11712.124;31674 B11712.101;29241 B11712.125;31811 B11712.103;38298 B11712.126;38404 B11712.105;38918 B11712.127;39057 B11712.107;37250 B11712.128;38954 B11712.109;37545 B11712.129;39824 B11712.111;41228 B11712.130;41319 B11712.113;41384 B11712.131;41441 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 1 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-89201) 16777216, degreeTerms% "09612 1;09616 -1;18663 -1;20174 -1;20414 -1;21131 -1;28287 -1;28599 -1;31349 -1;31473 -1;28346 -1;31650 -1;29203 -1;31769 -1;38287 -1;38395 -1;38911 -1;39032 -1;27323 -1;29175 -1;29241 -1;31811 -1;37230 -1;37339 -1;38918 -1;39057 -1;37288 -1;38996 -1;37545 -1;39824 -1;41236 -1;41327 -1;41384 -1;41441 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09616 B11712.83;18663 B11712.132;20174 B11712.86;20414 B11712.117;21131 B11712.87;28287 B11712.133;28599 B11712.90;31349 B11712.119;31473 B11712.91;28346 B11712.134;31650 B11712.94;29203 B11712.121;31769 B11712.95;38287 B11712.135;38395 B11712.98;38911 B11712.123;39032 B11712.99;27323 B11712.136;29175 B11712.102;29241 B11712.125;31811 B11712.103;37230 B11712.137;37339 B11712.106;38918 B11712.127;39057 B11712.107;37288 B11712.138;38996 B11712.110;37545 B11712.129;39824 B11712.111;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 2 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1354839) 67108864, degreeTerms% "09612 1;09615 -1;24225 -1;24986 -1;28281 -1;28588 -1;28287 -1;28599 -1;31349 -1;31473 -1;32632 -1;35053 -1;37225 -1;37316 -1;38287 -1;38395 -1;38911 -1;39032 -1;32639 -1;35066 -1;38298 -1;38404 -1;37230 -1;37339 -1;38918 -1;39057 -1;41135 -1;41166 -1;41228 -1;41319 -1;41236 -1;41327 -1;41384 -1;41441 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09615 B11712.83;24225 B11712.140;24986 B11712.88;28281 B11712.118;28588 B11712.89;28287 B11712.133;28599 B11712.90;31349 B11712.119;31473 B11712.91;32632 B11712.141;35053 B11712.96;37225 B11712.122;37316 B11712.97;38287 B11712.135;38395 B11712.98;38911 B11712.123;39032 B11712.99;32639 B11712.142;35066 B11712.104;38298 B11712.126;38404 B11712.105;37230 B11712.137;37339 B11712.106;38918 B11712.127;39057 B11712.107;41135 B11712.143;41166 B11712.112;41228 B11712.130;41319 B11712.113;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-1072617) 67108864, degreeTerms% "09612 1;09614 -1;25762 -1;27555 -1;27302 -1;29137 -1;28346 -1;31650 -1;29203 -1;31769 -1;32632 -1;35053 -1;37225 -1;37316 -1;38287 -1;38395 -1;38911 -1;39032 -1;37043 -1;38796 -1;37250 -1;38954 -1;37288 -1;38996 -1;37545 -1;39824 -1;41135 -1;41166 -1;41228 -1;41319 -1;41236 -1;41327 -1;41384 -1;41441 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09614 B11712.83;25762 B11712.144;27555 B11712.92;27302 B11712.120;29137 B11712.93;28346 B11712.134;31650 B11712.94;29203 B11712.121;31769 B11712.95;32632 B11712.141;35053 B11712.96;37225 B11712.122;37316 B11712.97;38287 B11712.135;38395 B11712.98;38911 B11712.123;39032 B11712.99;37043 B11712.145;38796 B11712.108;37250 B11712.128;38954 B11712.109;37288 B11712.138;38996 B11712.110;37545 B11712.129;39824 B11712.111;41135 B11712.143;41166 B11712.112;41228 B11712.130;41319 B11712.113;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 4 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 1), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09612 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2671) 2097152, degreeTerms% "09612 1;09613 -1;25777 -1;27574 -1;28322 -1;31674 -1;27323 -1;29175 -1;29241 -1;31811 -1;32639 -1;35066 -1;38298 -1;38404 -1;37230 -1;37339 -1;38918 -1;39057 -1;37043 -1;38796 -1;37250 -1;38954 -1;37288 -1;38996 -1;37545 -1;39824 -1;41135 -1;41166 -1;41228 -1;41319 -1;41236 -1;41327 -1;41384 -1;41441 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09613 B11712.83;25777 B11712.146;27574 B11712.100;28322 B11712.124;31674 B11712.101;27323 B11712.136;29175 B11712.102;29241 B11712.125;31811 B11712.103;32639 B11712.142;35066 B11712.104;38298 B11712.126;38404 B11712.105;37230 B11712.137;37339 B11712.106;38918 B11712.127;39057 B11712.107;37043 B11712.145;38796 B11712.108;37250 B11712.128;38954 B11712.109;37288 B11712.138;38996 B11712.110;37545 B11712.129;39824 B11712.111;41135 B11712.143;41166 B11712.112;41228 B11712.130;41319 B11712.113;41236 B11712.139;41327 B11712.114;41384 B11712.131;41441 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 5 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (645681) 67108864, degreeTerms% "09619 1;09623 -1;18253 -1;20167 -2;21132 -1;24987 -1;28589 -2;31474 -1;27557 -2;29141 -2;31653 -2;31773 -2;35055 -2;37318 -2;38396 -2;39034 -2;38799 -1;38958 -2;39828 -1;41167 -1;41320 -2;41442 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09623 B11712.147;18253 B11712.84;20167 B11712.85;20167 B11712.86;21132 B11712.87;24987 B11712.88;28589 B11712.89;28589 B11712.90;31474 B11712.91;27557 B11712.92;29141 B11712.93;31653 B11712.94;31773 B11712.95;35055 B11712.96;37318 B11712.97;38396 B11712.98;39034 B11712.99;27557 B11712.100;31653 B11712.101;29141 B11712.102;31773 B11712.103;35055 B11712.104;38396 B11712.105;37318 B11712.106;39034 B11712.107;38799 B11712.108;38958 B11712.109;38958 B11712.110;39828 B11712.111;41167 B11712.112;41320 B11712.113;41320 B11712.114;41442 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 0 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows11744
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows11760

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-171119) 8388608, degreeTerms% "09619 1;09622 -1;18637 -1;20167 -1;20417 -1;21132 -1;28282 -1;28589 -1;31350 -1;31474 -1;27305 -1;29141 -1;29207 -2;31773 -2;37226 -1;37318 -1;38912 -2;39034 -2;28325 -1;31653 -1;38288 -1;38396 -1;37254 -1;38958 -1;37549 -1;39828 -1;41229 -1;41320 -1;41385 -1;41442 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09622 B11712.147;18637 B11712.116;20167 B11712.85;20417 B11712.117;21132 B11712.87;28282 B11712.118;28589 B11712.89;31350 B11712.119;31474 B11712.91;27305 B11712.120;29141 B11712.93;29207 B11712.121;31773 B11712.95;37226 B11712.148;37318 B11712.97;38912 B11712.123;39034 B11712.99;28325 B11712.124;31653 B11712.101;29207 B11712.125;31773 B11712.103;38288 B11712.126;38396 B11712.105;38912 B11712.127;39034 B11712.107;37254 B11712.128;38958 B11712.109;37549 B11712.129;39828 B11712.111;41229 B11712.130;41320 B11712.113;41385 B11712.131;41442 B11712.115"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-171119) 8388608, degreeTerms% "09619 1;09622 -1;18637 -1;20167 -1;20417 -1;21132 -1;28282 -1;28589 -1;31350 -1;31474 -1;28325 -1;31653 -1;29207 -2;31773 -2;38288 -1;38396 -1;38912 -2;39034 -2;27305 -1;29141 -1;37226 -1;37318 -1;37254 -1;38958 -1;37549 -1;39828 -1;41229 -1;41320 -1;41385 -1;41442 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09622 B11712.147;18637 B11712.116;20167 B11712.85;20417 B11712.117;21132 B11712.87;28282 B11712.118;28589 B11712.89;31350 B11712.119;31474 B11712.91;27305 B11712.120;29141 B11712.93;29207 B11712.121;31773 B11712.95;37226 B11712.148;37318 B11712.97;38912 B11712.123;39034 B11712.99;28325 B11712.124;31653 B11712.101;29207 B11712.125;31773 B11712.103;38288 B11712.126;38396 B11712.105;38912 B11712.127;39034 B11712.107;37254 B11712.128;38958 B11712.109;37549 B11712.129;39828 B11712.111;41229 B11712.130;41320 B11712.113;41385 B11712.131;41442 B11712.115"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-2942143) 67108864, degreeTerms% "09619 1;09621 -1;24226 -1;24987 -1;28282 -2;28589 -2;31350 -1;31474 -1;32634 -2;35055 -2;37226 -2;37318 -2;38288 -2;38396 -2;38912 -2;39034 -2;41136 -1;41167 -1;41229 -2;41320 -2;41385 -1;41442 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09621 B11712.147;24226 B11712.140;24987 B11712.88;28282 B11712.118;28589 B11712.89;28282 B11712.133;28589 B11712.90;31350 B11712.119;31474 B11712.91;32634 B11712.141;35055 B11712.96;37226 B11712.148;37318 B11712.97;38288 B11712.135;38396 B11712.98;38912 B11712.123;39034 B11712.99;32634 B11712.142;35055 B11712.104;38288 B11712.126;38396 B11712.105;37226 B11712.137;37318 B11712.106;38912 B11712.127;39034 B11712.107;41136 B11712.143;41167 B11712.112;41229 B11712.130;41320 B11712.113;41229 B11712.139;41320 B11712.114;41385 B11712.131;41442 B11712.115"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 3 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-188877) 33554432, degreeTerms% "09619 1;09620 -1;25765 -1;27557 -1;27305 -1;29141 -1;28325 -1;31653 -1;29207 -1;31773 -1;32634 -1;35055 -1;37226 -1;37318 -1;38288 -1;38396 -1;38912 -1;39034 -1;37045 -1;38799 -1;37254 -2;38958 -2;37549 -1;39828 -1;41136 -1;41167 -1;41229 -2;41320 -2;41385 -1;41442 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09620 B11712.147;25765 B11712.144;27557 B11712.92;27305 B11712.120;29141 B11712.93;28325 B11712.134;31653 B11712.94;29207 B11712.121;31773 B11712.95;32634 B11712.141;35055 B11712.96;37226 B11712.148;37318 B11712.97;38288 B11712.135;38396 B11712.98;38912 B11712.123;39034 B11712.99;37045 B11712.145;38799 B11712.108;37254 B11712.128;38958 B11712.109;37254 B11712.138;38958 B11712.110;37549 B11712.129;39828 B11712.111;41136 B11712.143;41167 B11712.112;41229 B11712.130;41320 B11712.113;41229 B11712.139;41320 B11712.114;41385 B11712.131;41442 B11712.115"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 4 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 2), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09619 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-188877) 33554432, degreeTerms% "09619 1;09620 -1;25765 -1;27557 -1;28325 -1;31653 -1;27305 -1;29141 -1;29207 -1;31773 -1;32634 -1;35055 -1;38288 -1;38396 -1;37226 -1;37318 -1;38912 -1;39034 -1;37045 -1;38799 -1;37254 -2;38958 -2;37549 -1;39828 -1;41136 -1;41167 -1;41229 -2;41320 -2;41385 -1;41442 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09620 B11712.147;25765 B11712.144;27557 B11712.92;27305 B11712.120;29141 B11712.93;28325 B11712.134;31653 B11712.94;29207 B11712.121;31773 B11712.95;32634 B11712.141;35055 B11712.96;37226 B11712.148;37318 B11712.97;38288 B11712.135;38396 B11712.98;38912 B11712.123;39034 B11712.99;37045 B11712.145;38799 B11712.108;37254 B11712.128;38958 B11712.109;37254 B11712.138;38958 B11712.110;37549 B11712.129;39828 B11712.111;41136 B11712.143;41167 B11712.112;41229 B11712.130;41320 B11712.113;41229 B11712.139;41320 B11712.114;41385 B11712.131;41442 B11712.115"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (199851) 67108864, degreeTerms% "09624 1;09630 -1;18254 -1;20168 -1;20176 -1;21134 -1;24988 -1;28591 -1;28602 -1;31476 -1;27556 -1;29142 -1;31654 -1;31775 -1;35046 -1;37319 -1;38397 -1;39035 -1;27576 -1;31676 -1;29178 -1;31814 -1;35061 -1;38407 -1;37341 -1;39059 -1;38803 -1;38962 -1;39001 -1;39833 -1;41168 -1;41321 -1;41329 -1;41443 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09630 B11712.83;18254 B11712.84;20168 B11712.85;20176 B11712.86;21134 B11712.87;24988 B11712.88;28591 B11712.89;28602 B11712.90;31476 B11712.91;27556 B11712.92;29142 B11712.93;31654 B11712.94;31775 B11712.95;35046 B11712.96;37319 B11712.97;38397 B11712.98;39035 B11712.99;27576 B11712.100;31676 B11712.101;29178 B11712.102;31814 B11712.103;35061 B11712.104;38407 B11712.105;37341 B11712.106;39059 B11712.107;38803 B11712.108;38962 B11712.109;39001 B11712.110;39833 B11712.111;41168 B11712.112;41321 B11712.113;41329 B11712.114;41443 B11712.115"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1129595) 67108864, degreeTerms% "09624 1;09629 -1;18638 -1;20168 -1;20420 -1;21134 -1;28283 -1;28591 -1;31351 -1;31476 -1;27305 -1;29142 -1;29211 -1;31775 -1;37226 -1;37319 -1;38913 -1;39035 -1;28330 -1;31676 -1;29246 -1;31814 -1;38300 -1;38407 -1;38920 -1;39059 -1;37257 -1;38962 -1;37553 -1;39833 -1;41230 -1;41321 -1;41386 -1;41443 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09629 B11712.83;18638 B11712.116;20168 B11712.85;20420 B11712.117;21134 B11712.87;28283 B11712.118;28591 B11712.89;31351 B11712.119;31476 B11712.91;27305 B11712.149;29142 B11712.93;29211 B11712.121;31775 B11712.95;37226 B11712.122;37319 B11712.97;38913 B11712.123;39035 B11712.99;28330 B11712.124;31676 B11712.101;29246 B11712.125;31814 B11712.103;38300 B11712.126;38407 B11712.105;38920 B11712.127;39059 B11712.107;37257 B11712.128;38962 B11712.109;37553 B11712.129;39833 B11712.111;41230 B11712.130;41321 B11712.113;41386 B11712.131;41443 B11712.115"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-525533) 67108864, degreeTerms% "09624 1;09628 -1;18665 -1;20176 -1;20420 -1;21134 -1;28289 -1;28602 -1;31351 -1;31476 -1;28349 -1;31654 -1;29211 -1;31775 -1;38289 -1;38397 -1;38913 -1;39035 -1;27325 -1;29178 -1;29246 -1;31814 -1;37232 -1;37341 -1;38920 -1;39059 -1;37292 -1;39001 -1;37553 -1;39833 -1;41238 -1;41329 -1;41386 -1;41443 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09628 B11712.83;18665 B11712.132;20176 B11712.86;20420 B11712.117;21134 B11712.87;28289 B11712.133;28602 B11712.90;31351 B11712.119;31476 B11712.91;28349 B11712.134;31654 B11712.94;29211 B11712.121;31775 B11712.95;38289 B11712.135;38397 B11712.98;38913 B11712.123;39035 B11712.99;27325 B11712.136;29178 B11712.102;29246 B11712.125;31814 B11712.103;37232 B11712.137;37341 B11712.106;38920 B11712.127;39059 B11712.107;37292 B11712.138;39001 B11712.110;37553 B11712.129;39833 B11712.111;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-115891) 33554432, degreeTerms% "09624 1;09627 -1;24227 -1;24988 -1;28283 -1;28591 -1;28289 -1;28602 -1;31351 -1;31476 -1;32617 -1;35046 -1;37226 -1;37319 -1;38289 -1;38397 -1;38913 -1;39035 -1;32637 -1;35061 -1;38300 -1;38407 -1;37232 -1;37341 -1;38920 -1;39059 -1;41137 -1;41168 -1;41230 -1;41321 -1;41238 -1;41329 -1;41386 -1;41443 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09627 B11712.83;24227 B11712.140;24988 B11712.88;28283 B11712.118;28591 B11712.89;28289 B11712.133;28602 B11712.90;31351 B11712.119;31476 B11712.91;32617 B11712.141;35046 B11712.96;37226 B11712.122;37319 B11712.97;38289 B11712.135;38397 B11712.98;38913 B11712.123;39035 B11712.99;32637 B11712.142;35061 B11712.104;38300 B11712.126;38407 B11712.105;37232 B11712.137;37341 B11712.106;38920 B11712.127;39059 B11712.107;41137 B11712.143;41168 B11712.112;41230 B11712.130;41321 B11712.113;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (477639) 67108864, degreeTerms% "09624 1;09626 -1;25741 -1;27556 -1;27305 -1;29142 -1;28349 -1;31654 -1;29211 -1;31775 -1;32617 -1;35046 -1;37226 -1;37319 -1;38289 -1;38397 -1;38913 -1;39035 -1;37047 -1;38803 -1;37257 -1;38962 -1;37292 -1;39001 -1;37553 -1;39833 -1;41137 -1;41168 -1;41230 -1;41321 -1;41238 -1;41329 -1;41386 -1;41443 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09626 B11712.83;25741 B11712.144;27556 B11712.92;27305 B11712.149;29142 B11712.93;28349 B11712.134;31654 B11712.94;29211 B11712.121;31775 B11712.95;32617 B11712.141;35046 B11712.96;37226 B11712.122;37319 B11712.97;38289 B11712.135;38397 B11712.98;38913 B11712.123;39035 B11712.99;37047 B11712.145;38803 B11712.108;37257 B11712.128;38962 B11712.109;37292 B11712.138;39001 B11712.110;37553 B11712.129;39833 B11712.111;41137 B11712.143;41168 B11712.112;41230 B11712.130;41321 B11712.113;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09624 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (403793) 67108864, degreeTerms% "09624 1;09625 -1;25778 -1;27576 -1;28330 -1;31676 -1;27325 -1;29178 -1;29246 -1;31814 -1;32637 -1;35061 -1;38300 -1;38407 -1;37232 -1;37341 -1;38920 -1;39059 -1;37047 -1;38803 -1;37257 -1;38962 -1;37292 -1;39001 -1;37553 -1;39833 -1;41137 -1;41168 -1;41230 -1;41321 -1;41238 -1;41329 -1;41386 -1;41443 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09625 B11712.83;25778 B11712.146;27576 B11712.100;28330 B11712.124;31676 B11712.101;27325 B11712.136;29178 B11712.102;29246 B11712.125;31814 B11712.103;32637 B11712.142;35061 B11712.104;38300 B11712.126;38407 B11712.105;37232 B11712.137;37341 B11712.106;38920 B11712.127;39059 B11712.107;37047 B11712.145;38803 B11712.108;37257 B11712.128;38962 B11712.109;37292 B11712.138;39001 B11712.110;37553 B11712.129;39833 B11712.111;41137 B11712.143;41168 B11712.112;41230 B11712.130;41321 B11712.113;41238 B11712.139;41329 B11712.114;41386 B11712.131;41443 B11712.115"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (167943) 16777216, degreeTerms% "09631 1;09637 -1;18255 -1;20169 -1;20175 -1;21135 -1;24989 -1;28592 -1;28601 -1;31477 -1;27559 -1;29144 -1;31655 -1;31776 -1;35054 -1;37320 -1;38398 -1;39036 -1;27566 -1;31675 -1;29176 -1;31813 -1;35048 -1;38406 -1;37340 -1;39058 -1;38804 -1;38963 -1;39000 -1;39834 -1;41169 -1;41322 -1;41328 -1;41444 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09637 B11712.83;18255 B11712.84;20169 B11712.85;20175 B11712.86;21135 B11712.87;24989 B11712.88;28592 B11712.89;28601 B11712.90;31477 B11712.91;27559 B11712.92;29144 B11712.93;31655 B11712.94;31776 B11712.95;35054 B11712.96;37320 B11712.97;38398 B11712.98;39036 B11712.99;27566 B11712.100;31675 B11712.101;29176 B11712.102;31813 B11712.103;35048 B11712.104;38406 B11712.105;37340 B11712.106;39058 B11712.107;38804 B11712.108;38963 B11712.109;39000 B11712.110;39834 B11712.111;41169 B11712.112;41322 B11712.113;41328 B11712.114;41444 B11712.115"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1431703) 67108864, degreeTerms% "09631 1;09636 -1;18639 -1;20169 -1;20421 -1;21135 -1;28284 -1;28592 -1;31352 -1;31477 -1;27306 -1;29144 -1;29212 -1;31776 -1;37227 -1;37320 -1;38914 -1;39036 -1;28328 -1;31675 -1;29245 -1;31813 -1;38299 -1;38406 -1;38919 -1;39058 -1;37258 -1;38963 -1;37554 -1;39834 -1;41231 -1;41322 -1;41387 -1;41444 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09636 B11712.83;18639 B11712.116;20169 B11712.85;20421 B11712.117;21135 B11712.87;28284 B11712.118;28592 B11712.89;31352 B11712.119;31477 B11712.91;27306 B11712.120;29144 B11712.93;29212 B11712.121;31776 B11712.95;37227 B11712.122;37320 B11712.97;38914 B11712.123;39036 B11712.99;28328 B11712.124;31675 B11712.101;29245 B11712.125;31813 B11712.103;38299 B11712.126;38406 B11712.105;38919 B11712.127;39058 B11712.107;37258 B11712.128;38963 B11712.109;37554 B11712.129;39834 B11712.111;41231 B11712.130;41322 B11712.113;41387 B11712.131;41444 B11712.115"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-6115899) 67108864, degreeTerms% "09631 1;09635 -1;18664 -1;20175 -1;20421 -1;21135 -1;28288 -1;28601 -1;31352 -1;31477 -1;28351 -1;31655 -1;29212 -1;31776 -1;38290 -1;38398 -1;38914 -1;39036 -1;27324 -1;29176 -1;29245 -1;31813 -1;37231 -1;37340 -1;38919 -1;39058 -1;37291 -1;39000 -1;37554 -1;39834 -1;41237 -1;41328 -1;41387 -1;41444 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09635 B11712.83;18664 B11712.132;20175 B11712.86;20421 B11712.117;21135 B11712.87;28288 B11712.133;28601 B11712.90;31352 B11712.119;31477 B11712.91;28351 B11712.134;31655 B11712.94;29212 B11712.121;31776 B11712.95;38290 B11712.135;38398 B11712.98;38914 B11712.123;39036 B11712.99;27324 B11712.136;29176 B11712.102;29245 B11712.125;31813 B11712.103;37231 B11712.150;37340 B11712.106;38919 B11712.127;39058 B11712.107;37291 B11712.138;39000 B11712.110;37554 B11712.129;39834 B11712.111;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex2 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 2 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2616173) 67108864, degreeTerms% "09631 1;09634 -1;24228 -1;24989 -1;28284 -1;28592 -1;28288 -1;28601 -1;31352 -1;31477 -1;32633 -1;35054 -1;37227 -1;37320 -1;38290 -1;38398 -1;38914 -1;39036 -1;32619 -1;35048 -1;38299 -1;38406 -1;37231 -1;37340 -1;38919 -1;39058 -1;41138 -1;41169 -1;41231 -1;41322 -1;41237 -1;41328 -1;41387 -1;41444 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09634 B11712.83;24228 B11712.140;24989 B11712.88;28284 B11712.118;28592 B11712.89;28288 B11712.133;28601 B11712.90;31352 B11712.119;31477 B11712.91;32633 B11712.141;35054 B11712.96;37227 B11712.122;37320 B11712.97;38290 B11712.135;38398 B11712.98;38914 B11712.123;39036 B11712.99;32619 B11712.142;35048 B11712.104;38299 B11712.126;38406 B11712.105;37231 B11712.150;37340 B11712.106;38919 B11712.127;39058 B11712.107;41138 B11712.143;41169 B11712.112;41231 B11712.130;41322 B11712.113;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1883, (0, 1), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v09631 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-308089) 67108864, degreeTerms% "09631 1;09633 -1;25766 -1;27559 -1;27306 -1;29144 -1;28351 -1;31655 -1;29212 -1;31776 -1;32633 -1;35054 -1;37227 -1;37320 -1;38290 -1;38398 -1;38914 -1;39036 -1;37049 -1;38804 -1;37258 -1;38963 -1;37291 -1;39000 -1;37554 -1;39834 -1;41138 -1;41169 -1;41231 -1;41322 -1;41237 -1;41328 -1;41387 -1;41444 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "09633 B11712.83;25766 B11712.144;27559 B11712.92;27306 B11712.120;29144 B11712.93;28351 B11712.134;31655 B11712.94;29212 B11712.121;31776 B11712.95;32633 B11712.141;35054 B11712.96;37227 B11712.122;37320 B11712.97;38290 B11712.135;38398 B11712.98;38914 B11712.123;39036 B11712.99;37049 B11712.145;38804 B11712.108;37258 B11712.128;38963 B11712.109;37291 B11712.138;39000 B11712.110;37554 B11712.129;39834 B11712.111;41138 B11712.143;41169 B11712.112;41231 B11712.130;41322 B11712.113;41237 B11712.139;41328 B11712.114;41387 B11712.131;41444 B11712.115"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01883.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 4 row15
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK15)

noncomputable def rows : List WeightedRow := [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]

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

end EN.Certificate.ReplayDegreeRows.Rows11760
end
