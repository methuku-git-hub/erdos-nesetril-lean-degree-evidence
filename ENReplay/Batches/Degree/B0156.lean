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
public import EN.Certificate.ReplayCatalogueKeys.Size6Part011
public import EN.Certificate.ReplayDegreeMaskMoves.Rows09984
public import EN.Certificate.ReplayDegreeMaskRows.Size6Mask00956
public import ENReplay.Keys.P016
public import ENReplay.Keys.P031
public import ENReplay.Keys.P032
public import ENReplay.Keys.P033
public import ENReplay.Keys.P035
public import ENReplay.Keys.P036
public import ENReplay.Keys.P043
public import ENReplay.Keys.P044
public import ENReplay.Keys.P047
public import ENReplay.Keys.P048
public import ENReplay.Keys.P050
public import ENReplay.Keys.P051
public import ENReplay.Keys.P054
public import ENReplay.Keys.P056
public import ENReplay.Keys.P057
public import ENReplay.Keys.P058
public import ENReplay.Keys.P059
public import ENReplay.Keys.P060
public import ENReplay.Keys.P061
public import ENReplay.Keys.P062
public import EN.Certificate.ReplayMin.Minimum5
public import EN.Certificate.ReplayCatalogueKeys.Size5Part003
public import EN.Certificate.ReplayCatalogueKeys.Size6Part008
public import EN.Certificate.ReplayCatalogueKeys.Size6Part010
public import EN.Certificate.ReplayCatalogueKeys.Size6Part013
public import EN.Certificate.ReplayCompact.Counts6Part014
public import EN.Certificate.ReplayCompact.Counts6Part016
public import EN.Certificate.ReplayCompact.Counts6Part017
public import EN.Certificate.ReplayCompact.Counts6Part018
public import EN.Certificate.ReplayDegreeMaskRows.Size5Mask00062
public import EN.Certificate.ReplayPreparedTargets
public import ENReplay.Keys.P007
public import ENReplay.Keys.P013
public import ENReplay.Keys.P015
public import ENReplay.Keys.P017
public import ENReplay.Keys.P020
public import ENReplay.Keys.P021
public import ENReplay.Keys.P022
public import ENReplay.Keys.P024
public import ENReplay.Keys.P025
public import ENReplay.Keys.P026
public import ENReplay.Keys.P027
public import ENReplay.Keys.P028

@[expose] public section

section
namespace EN.Certificate.ReplayDegreeRows.Rows09984

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-476239) 67108864, degreeTerms% "08418 1;08422 -1;18506 -1;19177 -1;20384 -1;20871 -1;25810 -1;26254 -1;28954 -1;30382 -1;25892 -1;26354 -1;30470 -1;30610 -1;30549 -1;30686 -1;36882 -1;36937 -1;28703 -1;32768 -1;29936 -1;33871 -1;37115 -1;37169 -1;37508 -1;37535 -1;37280 -1;37358 -1;37563 -1;37594 -1;37632 -1;37683 -1;37742 -1;37807 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08422 B09984.0;18506 B09984.1;19177 B09984.2;20384 B09984.3;20871 B09984.4;25810 B09984.5;26254 B09984.6;28954 B09984.7;30382 B09984.8;25892 B09984.9;26354 B09984.10;30470 B09984.11;30610 B09984.12;30549 B09984.13;30686 B09984.14;36882 B09984.15;36937 B09984.16;28703 B09984.17;32768 B09984.18;29936 B09984.19;33871 B09984.20;37115 B09984.21;37169 B09984.22;37508 B09984.23;37535 B09984.24;37280 B09984.25;37358 B09984.26;37563 B09984.27;37594 B09984.28;37632 B09984.29;37683 B09984.30;37742 B09984.31;37807 B09984.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 1 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (1500505) 33554432, degreeTerms% "08418 1;08421 -1;18854 -1;19246 -1;25810 -2;26254 -2;28954 -1;30382 -1;20839 -1;20905 -1;30549 -2;30686 -2;36882 -1;36937 -1;34910 -1;35018 -1;37115 -2;37169 -2;37508 -1;37535 -1;35692 -1;35791 -1;37632 -2;37683 -2;37742 -1;37807 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08421 B09984.33;18854 B09984.34;19246 B09984.35;25810 B09984.5;26254 B09984.6;25810 B09984.36;26254 B09984.37;28954 B09984.7;30382 B09984.8;20839 B09984.38;20905 B09984.39;30549 B09984.13;30686 B09984.14;30549 B09984.40;30686 B09984.41;36882 B09984.15;36937 B09984.16;34910 B09984.42;35018 B09984.43;37115 B09984.21;37169 B09984.22;37115 B09984.44;37169 B09984.45;37508 B09984.23;37535 B09984.24;35692 B09984.46;35791 B09984.47;37632 B09984.29;37683 B09984.30;37632 B09984.48;37683 B09984.49;37742 B09984.31;37807 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-968349) 33554432, degreeTerms% "08418 1;08420 -1;18873 -1;19280 -1;25892 -2;26354 -2;30470 -1;30610 -1;20839 -1;20905 -1;30549 -2;30686 -2;36882 -1;36937 -1;34934 -1;35060 -1;37280 -2;37358 -2;37563 -1;37594 -1;35692 -1;35791 -1;37632 -2;37683 -2;37742 -1;37807 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08420 B09984.33;18873 B09984.50;19280 B09984.51;25892 B09984.9;26354 B09984.10;25892 B09984.52;26354 B09984.53;30470 B09984.11;30610 B09984.12;20839 B09984.38;20905 B09984.39;30549 B09984.13;30686 B09984.14;30549 B09984.40;30686 B09984.41;36882 B09984.15;36937 B09984.16;34934 B09984.54;35060 B09984.55;37280 B09984.25;37358 B09984.26;37280 B09984.56;37358 B09984.57;37563 B09984.27;37594 B09984.28;35692 B09984.46;35791 B09984.47;37632 B09984.29;37683 B09984.30;37632 B09984.48;37683 B09984.49;37742 B09984.31;37807 B09984.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 4 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (0, 5), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08418 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-351325) 33554432, degreeTerms% "08418 1;08419 -1;28095 -1;32545 -1;28703 -2;32768 -2;29936 -1;33871 -1;34910 -1;35018 -1;37115 -2;37169 -2;37508 -1;37535 -1;34934 -1;35060 -1;37280 -2;37358 -2;37563 -1;37594 -1;35692 -1;35791 -1;37632 -2;37683 -2;37742 -1;37807 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08419 B09984.33;28095 B09984.58;32545 B09984.59;28703 B09984.17;32768 B09984.18;28703 B09984.60;32768 B09984.61;29936 B09984.19;33871 B09984.20;34910 B09984.42;35018 B09984.43;37115 B09984.21;37169 B09984.22;37115 B09984.44;37169 B09984.45;37508 B09984.23;37535 B09984.24;34934 B09984.54;35060 B09984.55;37280 B09984.25;37358 B09984.26;37280 B09984.56;37358 B09984.57;37563 B09984.27;37594 B09984.28;35692 B09984.46;35791 B09984.47;37632 B09984.29;37683 B09984.30;37632 B09984.48;37683 B09984.49;37742 B09984.31;37807 B09984.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 5 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1469027) 33554432, degreeTerms% "08424 1;08430 -1;17712 -1;19178 -1;19181 -1;20872 -1;19247 -1;26255 -1;26258 -1;30383 -1;19283 -1;26356 -1;26360 -1;30613 -1;20906 -1;30687 -1;30688 -1;36941 -1;32537 -1;32735 -1;32756 -1;33858 -1;35021 -1;37173 -1;37175 -1;37537 -1;35064 -1;37363 -1;37365 -1;37597 -1;35794 -1;37685 -1;37686 -1;37808 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08430 B09984.33;17712 B09984.62;19178 B09984.2;19181 B09984.63;20872 B09984.4;19247 B09984.35;26255 B09984.6;26258 B09984.37;30383 B09984.8;19283 B09984.51;26356 B09984.10;26360 B09984.53;30613 B09984.12;20906 B09984.39;30687 B09984.14;30688 B09984.41;36941 B09984.16;32537 B09984.59;32735 B09984.18;32756 B09984.61;33858 B09984.20;35021 B09984.43;37173 B09984.22;37175 B09984.45;37537 B09984.24;35064 B09984.55;37363 B09984.26;37365 B09984.57;37597 B09984.28;35794 B09984.47;37685 B09984.30;37686 B09984.49;37808 B09984.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 0 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (544785) 33554432, degreeTerms% "08424 1;08429 -1;18481 -1;19178 -1;20375 -1;20872 -1;25811 -1;26255 -1;28937 -1;30383 -1;25894 -1;26356 -1;30472 -1;30613 -1;30550 -1;30687 -1;36886 -1;36941 -1;28670 -1;32735 -1;29928 -1;33858 -1;37112 -1;37173 -1;37507 -1;37537 -1;37285 -1;37363 -1;37566 -1;37597 -1;37634 -1;37685 -1;37743 -1;37808 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08429 B09984.33;18481 B09984.1;19178 B09984.2;20375 B09984.3;20872 B09984.4;25811 B09984.5;26255 B09984.6;28937 B09984.7;30383 B09984.8;25894 B09984.9;26356 B09984.10;30472 B09984.11;30613 B09984.12;30550 B09984.13;30687 B09984.14;36886 B09984.15;36941 B09984.16;28670 B09984.17;32735 B09984.18;29928 B09984.19;33858 B09984.20;37112 B09984.64;37173 B09984.22;37507 B09984.65;37537 B09984.24;37285 B09984.25;37363 B09984.26;37566 B09984.27;37597 B09984.28;37634 B09984.29;37685 B09984.30;37743 B09984.31;37808 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 1 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (1563549) 67108864, degreeTerms% "08424 1;08428 -1;18507 -1;19181 -1;20375 -1;20872 -1;25814 -1;26258 -1;28937 -1;30383 -1;25898 -1;26360 -1;30472 -1;30613 -1;30552 -1;30688 -1;36886 -1;36941 -1;28696 -1;32756 -1;29928 -1;33858 -1;37119 -1;37175 -1;37507 -1;37537 -1;37287 -1;37365 -1;37566 -1;37597 -1;37635 -1;37686 -1;37743 -1;37808 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08428 B09984.33;18507 B09984.66;19181 B09984.63;20375 B09984.3;20872 B09984.4;25814 B09984.36;26258 B09984.37;28937 B09984.7;30383 B09984.8;25898 B09984.52;26360 B09984.53;30472 B09984.11;30613 B09984.12;30552 B09984.40;30688 B09984.41;36886 B09984.15;36941 B09984.16;28696 B09984.60;32756 B09984.61;29928 B09984.19;33858 B09984.20;37119 B09984.44;37175 B09984.45;37507 B09984.65;37537 B09984.24;37287 B09984.56;37365 B09984.57;37566 B09984.27;37597 B09984.28;37635 B09984.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 2 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-13581523) 67108864, degreeTerms% "08424 1;08427 -1;18851 -1;19247 -1;25811 -1;26255 -1;25814 -1;26258 -1;28937 -1;30383 -1;20840 -1;20906 -1;30550 -1;30687 -1;30552 -1;30688 -1;36886 -1;36941 -1;34913 -1;35021 -1;37112 -1;37173 -1;37119 -1;37175 -1;37507 -1;37537 -1;35695 -1;35794 -1;37634 -1;37685 -1;37635 -1;37686 -1;37743 -1;37808 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08427 B09984.33;18851 B09984.67;19247 B09984.35;25811 B09984.5;26255 B09984.6;25814 B09984.36;26258 B09984.37;28937 B09984.7;30383 B09984.8;20840 B09984.38;20906 B09984.39;30550 B09984.13;30687 B09984.14;30552 B09984.40;30688 B09984.41;36886 B09984.15;36941 B09984.16;34913 B09984.42;35021 B09984.43;37112 B09984.64;37173 B09984.22;37119 B09984.44;37175 B09984.45;37507 B09984.65;37537 B09984.24;35695 B09984.46;35794 B09984.47;37634 B09984.29;37685 B09984.30;37635 B09984.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 3 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (5068397) 67108864, degreeTerms% "08424 1;08426 -1;18876 -1;19283 -1;25894 -1;26356 -1;25898 -1;26360 -1;30472 -1;30613 -1;20840 -1;20906 -1;30550 -1;30687 -1;30552 -1;30688 -1;36886 -1;36941 -1;34938 -1;35064 -1;37285 -1;37363 -1;37287 -1;37365 -1;37566 -1;37597 -1;35695 -1;35794 -1;37634 -1;37685 -1;37635 -1;37686 -1;37743 -1;37808 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08426 B09984.33;18876 B09984.50;19283 B09984.51;25894 B09984.9;26356 B09984.10;25898 B09984.52;26360 B09984.53;30472 B09984.11;30613 B09984.12;20840 B09984.38;20906 B09984.39;30550 B09984.13;30687 B09984.14;30552 B09984.40;30688 B09984.41;36886 B09984.15;36941 B09984.16;34938 B09984.54;35064 B09984.55;37285 B09984.25;37363 B09984.26;37287 B09984.56;37365 B09984.57;37566 B09984.27;37597 B09984.28;35695 B09984.46;35794 B09984.47;37634 B09984.29;37685 B09984.30;37635 B09984.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 4 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08424 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-3776837) 67108864, degreeTerms% "08424 1;08425 -1;28087 -1;32537 -1;28670 -1;32735 -1;28696 -1;32756 -1;29928 -1;33858 -1;34913 -1;35021 -1;37112 -1;37173 -1;37119 -1;37175 -1;37507 -1;37537 -1;34938 -1;35064 -1;37285 -1;37363 -1;37287 -1;37365 -1;37566 -1;37597 -1;35695 -1;35794 -1;37634 -1;37685 -1;37635 -1;37686 -1;37743 -1;37808 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08425 B09984.33;28087 B09984.58;32537 B09984.59;28670 B09984.17;32735 B09984.18;28696 B09984.60;32756 B09984.61;29928 B09984.19;33858 B09984.20;34913 B09984.42;35021 B09984.43;37112 B09984.64;37173 B09984.22;37119 B09984.44;37175 B09984.45;37507 B09984.65;37537 B09984.24;34938 B09984.54;35064 B09984.55;37285 B09984.25;37363 B09984.26;37287 B09984.56;37365 B09984.57;37566 B09984.27;37597 B09984.28;35695 B09984.46;35794 B09984.47;37634 B09984.29;37685 B09984.30;37635 B09984.48;37686 B09984.49;37743 B09984.31;37808 B09984.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 5 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (226951) 16777216, degreeTerms% "08431 1;08437 -1;17713 -1;19179 -1;19182 -1;20873 -1;19249 -1;26256 -1;26260 -1;30384 -1;19281 -1;26355 -1;26358 -1;30612 -1;20907 -1;30689 -1;30690 -1;36942 -1;32542 -1;32743 -1;32761 -1;33864 -1;35022 -1;37174 -1;37176 -1;37538 -1;35063 -1;37362 -1;37364 -1;37596 -1;35796 -1;37687 -1;37688 -1;37809 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08437 B09984.33;17713 B09984.62;19179 B09984.2;19182 B09984.63;20873 B09984.4;19249 B09984.35;26256 B09984.6;26260 B09984.37;30384 B09984.8;19281 B09984.51;26355 B09984.10;26358 B09984.53;30612 B09984.12;20907 B09984.39;30689 B09984.14;30690 B09984.41;36942 B09984.16;32542 B09984.59;32743 B09984.18;32761 B09984.61;33864 B09984.20;35022 B09984.43;37174 B09984.22;37176 B09984.45;37538 B09984.24;35063 B09984.55;37362 B09984.26;37364 B09984.57;37596 B09984.28;35796 B09984.47;37687 B09984.30;37688 B09984.49;37809 B09984.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 0 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (1200967) 67108864, degreeTerms% "08431 1;08436 -1;18488 -1;19179 -1;20381 -1;20873 -1;25812 -1;26256 -1;28949 -1;30384 -1;25893 -1;26355 -1;30471 -1;30612 -1;30553 -1;30689 -1;36887 -1;36942 -1;28685 -1;32743 -1;29933 -1;33864 -1;37118 -1;37174 -1;37510 -1;37538 -1;37284 -1;37362 -1;37565 -1;37596 -1;37636 -1;37687 -1;37744 -1;37809 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08436 B09984.33;18488 B09984.1;19179 B09984.2;20381 B09984.3;20873 B09984.4;25812 B09984.5;26256 B09984.6;28949 B09984.7;30384 B09984.8;25893 B09984.9;26355 B09984.10;30471 B09984.11;30612 B09984.12;30553 B09984.13;30689 B09984.14;36887 B09984.15;36942 B09984.16;28685 B09984.17;32743 B09984.18;29933 B09984.19;33864 B09984.20;37118 B09984.64;37174 B09984.22;37510 B09984.65;37538 B09984.24;37284 B09984.25;37362 B09984.26;37565 B09984.27;37596 B09984.28;37636 B09984.29;37687 B09984.30;37744 B09984.31;37809 B09984.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 1 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (1135529) 67108864, degreeTerms% "08431 1;08435 -1;18508 -1;19182 -1;20381 -1;20873 -1;25816 -1;26260 -1;28949 -1;30384 -1;25896 -1;26358 -1;30471 -1;30612 -1;30555 -1;30690 -1;36887 -1;36942 -1;28700 -1;32761 -1;29933 -1;33864 -1;37120 -1;37176 -1;37510 -1;37538 -1;37286 -1;37364 -1;37565 -1;37596 -1;37637 -1;37688 -1;37744 -1;37809 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08435 B09984.33;18508 B09984.66;19182 B09984.63;20381 B09984.3;20873 B09984.4;25816 B09984.36;26260 B09984.37;28949 B09984.7;30384 B09984.8;25896 B09984.52;26358 B09984.53;30471 B09984.11;30612 B09984.12;30555 B09984.40;30690 B09984.41;36887 B09984.15;36942 B09984.16;28700 B09984.60;32761 B09984.61;29933 B09984.19;33864 B09984.20;37120 B09984.44;37176 B09984.45;37510 B09984.65;37538 B09984.24;37286 B09984.56;37364 B09984.57;37565 B09984.27;37596 B09984.28;37637 B09984.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 2 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-11636355) 67108864, degreeTerms% "08431 1;08434 -1;18856 -1;19249 -1;25812 -1;26256 -1;25816 -1;26260 -1;28949 -1;30384 -1;20842 -1;20907 -1;30553 -1;30689 -1;30555 -1;30690 -1;36887 -1;36942 -1;34914 -1;35022 -1;37118 -1;37174 -1;37120 -1;37176 -1;37510 -1;37538 -1;35697 -1;35796 -1;37636 -1;37687 -1;37637 -1;37688 -1;37744 -1;37809 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08434 B09984.33;18856 B09984.34;19249 B09984.35;25812 B09984.5;26256 B09984.6;25816 B09984.36;26260 B09984.37;28949 B09984.7;30384 B09984.8;20842 B09984.38;20907 B09984.39;30553 B09984.13;30689 B09984.14;30555 B09984.40;30690 B09984.41;36887 B09984.15;36942 B09984.16;34914 B09984.42;35022 B09984.43;37118 B09984.64;37174 B09984.22;37120 B09984.44;37176 B09984.45;37510 B09984.65;37538 B09984.24;35697 B09984.46;35796 B09984.47;37636 B09984.29;37687 B09984.30;37637 B09984.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses13 row13 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 3 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (7696047) 67108864, degreeTerms% "08431 1;08433 -1;18874 -1;19281 -1;25893 -1;26355 -1;25896 -1;26358 -1;30471 -1;30612 -1;20842 -1;20907 -1;30553 -1;30689 -1;30555 -1;30690 -1;36887 -1;36942 -1;34937 -1;35063 -1;37284 -1;37362 -1;37286 -1;37364 -1;37565 -1;37596 -1;35697 -1;35796 -1;37636 -1;37687 -1;37637 -1;37688 -1;37744 -1;37809 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08433 B09984.33;18874 B09984.50;19281 B09984.51;25893 B09984.9;26355 B09984.10;25896 B09984.52;26358 B09984.53;30471 B09984.11;30612 B09984.12;20842 B09984.38;20907 B09984.39;30553 B09984.13;30689 B09984.14;30555 B09984.40;30690 B09984.41;36887 B09984.15;36942 B09984.16;34937 B09984.54;35063 B09984.55;37284 B09984.25;37362 B09984.26;37286 B09984.56;37364 B09984.57;37565 B09984.27;37596 B09984.28;35697 B09984.46;35796 B09984.47;37636 B09984.29;37687 B09984.30;37637 B09984.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses14 row14 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 4 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (0, 5), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08431 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3024855) 67108864, degreeTerms% "08431 1;08432 -1;28092 -1;32542 -1;28685 -1;32743 -1;28700 -1;32761 -1;29933 -1;33864 -1;34914 -1;35022 -1;37118 -1;37174 -1;37120 -1;37176 -1;37510 -1;37538 -1;34937 -1;35063 -1;37284 -1;37362 -1;37286 -1;37364 -1;37565 -1;37596 -1;35697 -1;35796 -1;37636 -1;37687 -1;37637 -1;37688 -1;37744 -1;37809 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08432 B09984.33;28092 B09984.58;32542 B09984.59;28685 B09984.17;32743 B09984.18;28700 B09984.60;32761 B09984.61;29933 B09984.19;33864 B09984.20;34914 B09984.42;35022 B09984.43;37118 B09984.64;37174 B09984.22;37120 B09984.44;37176 B09984.45;37510 B09984.65;37538 B09984.24;34937 B09984.54;35063 B09984.55;37284 B09984.25;37362 B09984.26;37286 B09984.56;37364 B09984.57;37565 B09984.27;37596 B09984.28;35697 B09984.46;35796 B09984.47;37636 B09984.29;37687 B09984.30;37637 B09984.48;37688 B09984.49;37744 B09984.31;37809 B09984.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses15 row15 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK15 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row15.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern15 sizeOK15 5 row15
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

end EN.Certificate.ReplayDegreeRows.Rows09984
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10000

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-403805) 67108864, degreeTerms% "03092 1;03094 -1;08444 -1;10479 -1;10710 -1;11529 -1;11000 -1;13829 -1;13968 -1;14329 -1;11249 -1;14831 -1;14874 -1;15200 -1;11791 -1;15456 -1;15489 -1;15634 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03094 B09984.68;08444 B09984.69;10479 B09984.70;10710 B09984.71;11529 B09984.72;11000 B09984.73;13829 B09984.74;13968 B09984.75;14329 B09984.76;11249 B09984.77;14831 B09984.78;14874 B09984.79;15200 B09984.80;11791 B09984.81;15456 B09984.82;15489 B09984.83;15634 B09984.84"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 3 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-968413) 67108864, degreeTerms% "03092 1;03106 -1;06658 -1;10479 -1;08069 -1;11529 -1;10414 -1;13829 -1;11483 -1;14329 -1;12876 -1;14831 -1;14492 -1;15200 -1;14685 -1;15456 -1;15127 -1;15634 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03106 B09984.68;06658 B09984.85;08069 B09984.86;10414 B09984.87;11483 B09984.88;10479 B09984.70;11529 B09984.72;13829 B09984.74;14329 B09984.76;12876 B09984.89;14492 B09984.90;14685 B09984.91;15127 B09984.92;14831 B09984.78;15200 B09984.80;15456 B09984.82;15634 B09984.84"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses1 row1 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 0 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1034457) 67108864, degreeTerms% "03092 1;03101 -1;06769 -1;10710 -1;08069 -1;11529 -1;10624 -1;13968 -1;11483 -1;14329 -1;13006 -1;14874 -1;14492 -1;15200 -1;14722 -1;15489 -1;15127 -1;15634 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03101 B09984.68;06769 B09984.93;08069 B09984.86;10624 B09984.94;11483 B09984.88;10710 B09984.71;11529 B09984.72;13968 B09984.75;14329 B09984.76;13006 B09984.95;14492 B09984.90;14722 B09984.96;15127 B09984.92;14874 B09984.79;15200 B09984.80;15489 B09984.83;15634 B09984.84"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 1 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-260991) 67108864, degreeTerms% "03092 1;03097 -1;08340 -1;11000 -1;10414 -1;13829 -1;10624 -1;13968 -1;11483 -1;14329 -1;11119 -1;11791 -1;14685 -1;15456 -1;14722 -1;15489 -1;15127 -1;15634 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03097 B09984.68;08340 B09984.97;10414 B09984.87;10624 B09984.94;11483 B09984.88;11000 B09984.73;13829 B09984.74;13968 B09984.75;14329 B09984.76;11119 B09984.98;14685 B09984.91;14722 B09984.96;15127 B09984.92;11791 B09984.81;15456 B09984.82;15489 B09984.83;15634 B09984.84"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 2 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03092 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-1604901) 67108864, degreeTerms% "03092 1;03093 -1;09158 -1;11249 -1;12876 -1;14831 -1;13006 -1;14874 -1;14492 -1;15200 -1;11119 -1;11791 -1;14685 -1;15456 -1;14722 -1;15489 -1;15127 -1;15634 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03093 B09984.68;09158 B09984.99;12876 B09984.89;13006 B09984.95;14492 B09984.90;11119 B09984.98;14685 B09984.91;14722 B09984.96;15127 B09984.92;11249 B09984.77;14831 B09984.78;14874 B09984.79;15200 B09984.80;11791 B09984.81;15456 B09984.82;15489 B09984.83;15634 B09984.84"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-701755) 67108864, degreeTerms% "08438 1;08444 -1;17714 -1;19183 -1;19195 -1;20874 -1;19250 -1;26261 -1;26276 -1;30386 -1;19291 -1;26367 -1;26381 -1;30627 -1;20908 -1;30692 -1;30699 -1;36958 -1;32533 -1;32729 -1;32753 -1;33853 -1;35036 -1;37195 -1;37202 -1;37539 -1;35083 -1;37388 -1;37393 -1;37598 -1;35812 -1;37689 -1;37692 -1;37810 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08444 B09984.33;17714 B09984.62;19183 B09984.2;19195 B09984.63;20874 B09984.4;19250 B09984.35;26261 B09984.6;26276 B09984.37;30386 B09984.8;19291 B09984.51;26367 B09984.10;26381 B09984.53;30627 B09984.12;20908 B09984.39;30692 B09984.14;30699 B09984.41;36958 B09984.16;32533 B09984.59;32729 B09984.18;32753 B09984.61;33853 B09984.20;35036 B09984.43;37195 B09984.22;37202 B09984.45;37539 B09984.24;35083 B09984.55;37388 B09984.26;37393 B09984.57;37598 B09984.100;35812 B09984.47;37689 B09984.30;37692 B09984.49;37810 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 0 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-19807) 67108864, degreeTerms% "08438 1;08443 -1;18476 -1;19183 -1;20370 -1;20874 -1;25817 -1;26261 -1;28930 -1;30386 -1;25905 -1;26367 -1;30481 -1;30627 -1;30557 -1;30692 -1;36903 -1;36958 -1;28664 -1;32729 -1;29924 -1;33853 -1;37107 -1;37195 -1;37502 -1;37539 -1;37310 -1;37388 -1;37567 -1;37598 -1;37638 -1;37689 -1;37745 -1;37810 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08443 B09984.33;18476 B09984.1;19183 B09984.2;20370 B09984.3;20874 B09984.4;25817 B09984.5;26261 B09984.6;28930 B09984.7;30386 B09984.8;25905 B09984.9;26367 B09984.10;30481 B09984.11;30627 B09984.12;30557 B09984.13;30692 B09984.14;36903 B09984.15;36958 B09984.16;28664 B09984.17;32729 B09984.18;29924 B09984.19;33853 B09984.20;37107 B09984.64;37195 B09984.22;37502 B09984.65;37539 B09984.24;37310 B09984.25;37388 B09984.26;37567 B09984.101;37598 B09984.100;37638 B09984.29;37689 B09984.30;37745 B09984.31;37810 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 1 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (235) 33554432, degreeTerms% "08438 1;08442 -1;18509 -1;19195 -1;20370 -1;20874 -1;25832 -1;26276 -1;28930 -1;30386 -1;25919 -1;26381 -1;30481 -1;30627 -1;30570 -1;30699 -1;36903 -1;36958 -1;28694 -1;32753 -1;29924 -1;33853 -1;37121 -1;37202 -1;37502 -1;37539 -1;37315 -1;37393 -1;37567 -1;37598 -1;37641 -1;37692 -1;37745 -1;37810 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08442 B09984.33;18509 B09984.66;19195 B09984.63;20370 B09984.3;20874 B09984.4;25832 B09984.36;26276 B09984.37;28930 B09984.7;30386 B09984.8;25919 B09984.52;26381 B09984.53;30481 B09984.11;30627 B09984.12;30570 B09984.40;30699 B09984.41;36903 B09984.15;36958 B09984.16;28694 B09984.60;32753 B09984.61;29924 B09984.19;33853 B09984.20;37121 B09984.102;37202 B09984.45;37502 B09984.65;37539 B09984.24;37315 B09984.56;37393 B09984.57;37567 B09984.101;37598 B09984.100;37641 B09984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 2 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-1680495) 67108864, degreeTerms% "08438 1;08441 -1;18846 -1;19250 -1;25817 -1;26261 -1;25832 -1;26276 -1;28930 -1;30386 -1;20844 -1;20908 -1;30557 -1;30692 -1;30570 -1;30699 -1;36903 -1;36958 -1;34916 -1;35036 -1;37107 -1;37195 -1;37121 -1;37202 -1;37502 -1;37539 -1;35713 -1;35812 -1;37638 -1;37689 -1;37641 -1;37692 -1;37745 -1;37810 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08441 B09984.33;18846 B09984.67;19250 B09984.35;25817 B09984.5;26261 B09984.6;25832 B09984.36;26276 B09984.37;28930 B09984.7;30386 B09984.8;20844 B09984.38;20908 B09984.39;30557 B09984.13;30692 B09984.14;30570 B09984.40;30699 B09984.41;36903 B09984.15;36958 B09984.16;34916 B09984.103;35036 B09984.43;37107 B09984.64;37195 B09984.22;37121 B09984.102;37202 B09984.45;37502 B09984.65;37539 B09984.24;35713 B09984.46;35812 B09984.47;37638 B09984.29;37689 B09984.30;37641 B09984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 3 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1664531) 67108864, degreeTerms% "08438 1;08440 -1;18884 -1;19291 -1;25905 -1;26367 -1;25919 -1;26381 -1;30481 -1;30627 -1;20844 -1;20908 -1;30557 -1;30692 -1;30570 -1;30699 -1;36903 -1;36958 -1;34957 -1;35083 -1;37310 -1;37388 -1;37315 -1;37393 -1;37567 -1;37598 -1;35713 -1;35812 -1;37638 -1;37689 -1;37641 -1;37692 -1;37745 -1;37810 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08440 B09984.33;18884 B09984.50;19291 B09984.51;25905 B09984.9;26367 B09984.10;25919 B09984.52;26381 B09984.53;30481 B09984.11;30627 B09984.12;20844 B09984.38;20908 B09984.39;30557 B09984.13;30692 B09984.14;30570 B09984.40;30699 B09984.41;36903 B09984.15;36958 B09984.16;34957 B09984.54;35083 B09984.55;37310 B09984.25;37388 B09984.26;37315 B09984.56;37393 B09984.57;37567 B09984.101;37598 B09984.100;35713 B09984.46;35812 B09984.47;37638 B09984.29;37689 B09984.30;37641 B09984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 4 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08438 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (-136505) 8388608, degreeTerms% "08438 1;08439 -1;28083 -1;32533 -1;28664 -1;32729 -1;28694 -1;32753 -1;29924 -1;33853 -1;34916 -1;35036 -1;37107 -1;37195 -1;37121 -1;37202 -1;37502 -1;37539 -1;34957 -1;35083 -1;37310 -1;37388 -1;37315 -1;37393 -1;37567 -1;37598 -1;35713 -1;35812 -1;37638 -1;37689 -1;37641 -1;37692 -1;37745 -1;37810 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08439 B09984.33;28083 B09984.58;32533 B09984.59;28664 B09984.17;32729 B09984.18;28694 B09984.60;32753 B09984.61;29924 B09984.19;33853 B09984.20;34916 B09984.103;35036 B09984.43;37107 B09984.64;37195 B09984.22;37121 B09984.102;37202 B09984.45;37502 B09984.65;37539 B09984.24;34957 B09984.54;35083 B09984.55;37310 B09984.25;37388 B09984.26;37315 B09984.56;37393 B09984.57;37567 B09984.101;37598 B09984.100;35713 B09984.46;35812 B09984.47;37638 B09984.29;37689 B09984.30;37641 B09984.48;37692 B09984.49;37745 B09984.31;37810 B09984.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 5 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-245089) 8388608, degreeTerms% "03129 1;03131 -1;08451 -1;10486 -1;10717 -1;11542 -1;11038 -1;13849 -1;13981 -1;14341 -1;11222 -1;14739 -1;14867 -1;15206 -1;11813 -1;15466 -1;15504 -1;15647 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03131 B09984.68;08451 B09984.69;10486 B09984.70;10717 B09984.71;11542 B09984.72;11038 B09984.73;13849 B09984.74;13981 B09984.75;14341 B09984.76;11222 B09984.77;14739 B09984.78;14867 B09984.79;15206 B09984.80;11813 B09984.81;15466 B09984.82;15504 B09984.83;15647 B09984.84"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 3 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-101095) 16777216, degreeTerms% "03129 1;03143 -1;06671 -1;10486 -1;08081 -1;11542 -1;10428 -1;13849 -1;11496 -1;14341 -1;12838 -1;14739 -1;14498 -1;15206 -1;14689 -1;15466 -1;15139 -1;15647 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03143 B09984.68;06671 B09984.85;08081 B09984.86;10428 B09984.87;11496 B09984.88;10486 B09984.70;11542 B09984.72;13849 B09984.74;14341 B09984.76;12838 B09984.89;14498 B09984.90;14689 B09984.91;15139 B09984.92;14739 B09984.78;15206 B09984.80;15466 B09984.82;15647 B09984.84"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses12 row12 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 0 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-223843) 8388608, degreeTerms% "03129 1;03138 -1;06782 -1;10717 -1;08081 -1;11542 -1;10652 -1;13981 -1;11496 -1;14341 -1;12974 -1;14867 -1;14498 -1;15206 -1;14761 -1;15504 -1;15139 -1;15647 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03138 B09984.68;06782 B09984.93;08081 B09984.86;10652 B09984.94;11496 B09984.88;10717 B09984.71;11542 B09984.72;13981 B09984.75;14341 B09984.76;12974 B09984.95;14498 B09984.90;14761 B09984.96;15139 B09984.92;14867 B09984.79;15206 B09984.80;15504 B09984.83;15647 B09984.84"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 1 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2365971) 67108864, degreeTerms% "03129 1;03134 -1;08374 -1;11038 -1;10428 -1;13849 -1;10652 -1;13981 -1;11496 -1;14341 -1;11139 -1;11813 -1;14689 -1;15466 -1;14761 -1;15504 -1;15139 -1;15647 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03134 B09984.68;08374 B09984.97;10428 B09984.87;10652 B09984.94;11496 B09984.88;11038 B09984.73;13849 B09984.74;13981 B09984.75;14341 B09984.76;11139 B09984.98;14689 B09984.91;14761 B09984.96;15139 B09984.92;11813 B09984.81;15466 B09984.82;15504 B09984.83;15647 B09984.84"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 2 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03129 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-201859) 33554432, degreeTerms% "03129 1;03130 -1;09115 -1;11222 -1;12838 -1;14739 -1;12974 -1;14867 -1;14498 -1;15206 -1;11139 -1;11813 -1;14689 -1;15466 -1;14761 -1;15504 -1;15139 -1;15647 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03130 B09984.68;09115 B09984.99;12838 B09984.89;12974 B09984.95;14498 B09984.90;11139 B09984.98;14689 B09984.91;14761 B09984.96;15139 B09984.92;11222 B09984.77;14739 B09984.78;14867 B09984.79;15206 B09984.80;11813 B09984.81;15466 B09984.82;15504 B09984.83;15647 B09984.84"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10000
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10016

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-2713893) 67108864, degreeTerms% "08445 1;08451 -1;17715 -1;19184 -1;19196 -1;20876 -1;19253 -1;26262 -1;26278 -1;30388 -1;19287 -1;26362 -1;26378 -1;30623 -1;20910 -1;30695 -1;30701 -1;36959 -1;32534 -1;32730 -1;32754 -1;33854 -1;35038 -1;37196 -1;37203 -1;37540 -1;35080 -1;37385 -1;37392 -1;37599 -1;35815 -1;37690 -1;37694 -1;37811 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08451 B09984.33;17715 B09984.62;19184 B09984.2;19196 B09984.63;20876 B09984.4;19253 B09984.35;26262 B09984.6;26278 B09984.37;30388 B09984.8;19287 B09984.51;26362 B09984.10;26378 B09984.53;30623 B09984.12;20910 B09984.39;30695 B09984.14;30701 B09984.41;36959 B09984.16;32534 B09984.59;32730 B09984.18;32754 B09984.61;33854 B09984.20;35038 B09984.43;37196 B09984.22;37203 B09984.45;37540 B09984.24;35080 B09984.55;37385 B09984.26;37392 B09984.57;37599 B09984.28;35815 B09984.47;37690 B09984.104;37694 B09984.49;37811 B09984.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses0 row0 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 0 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (676173) 67108864, degreeTerms% "08445 1;08450 -1;18477 -1;19184 -1;20371 -1;20876 -1;25818 -1;26262 -1;28932 -1;30388 -1;25900 -1;26362 -1;30476 -1;30623 -1;30560 -1;30695 -1;36904 -1;36959 -1;28666 -1;32730 -1;29925 -1;33854 -1;37108 -1;37196 -1;37503 -1;37540 -1;37307 -1;37385 -1;37568 -1;37599 -1;37639 -1;37690 -1;37746 -1;37811 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08450 B09984.33;18477 B09984.1;19184 B09984.2;20371 B09984.3;20876 B09984.4;25818 B09984.5;26262 B09984.6;28932 B09984.7;30388 B09984.8;25900 B09984.9;26362 B09984.10;30476 B09984.11;30623 B09984.12;30560 B09984.13;30695 B09984.14;36904 B09984.15;36959 B09984.16;28666 B09984.17;32730 B09984.18;29925 B09984.19;33854 B09984.20;37108 B09984.64;37196 B09984.22;37503 B09984.65;37540 B09984.24;37307 B09984.25;37385 B09984.26;37568 B09984.27;37599 B09984.28;37639 B09984.105;37690 B09984.104;37746 B09984.31;37811 B09984.32"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 1 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-1634727) 67108864, degreeTerms% "08445 1;08449 -1;18510 -1;19196 -1;20371 -1;20876 -1;25834 -1;26278 -1;28932 -1;30388 -1;25916 -1;26378 -1;30476 -1;30623 -1;30573 -1;30701 -1;36904 -1;36959 -1;28695 -1;32754 -1;29925 -1;33854 -1;37122 -1;37203 -1;37503 -1;37540 -1;37314 -1;37392 -1;37568 -1;37599 -1;37643 -1;37694 -1;37746 -1;37811 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08449 B09984.33;18510 B09984.66;19196 B09984.63;20371 B09984.3;20876 B09984.4;25834 B09984.36;26278 B09984.37;28932 B09984.7;30388 B09984.8;25916 B09984.52;26378 B09984.53;30476 B09984.11;30623 B09984.12;30573 B09984.40;30701 B09984.41;36904 B09984.15;36959 B09984.16;28695 B09984.60;32754 B09984.61;29925 B09984.19;33854 B09984.20;37122 B09984.102;37203 B09984.45;37503 B09984.65;37540 B09984.24;37314 B09984.56;37392 B09984.57;37568 B09984.27;37599 B09984.28;37643 B09984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses2 row2 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 2 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-772351) 8388608, degreeTerms% "08445 1;08448 -1;18852 -1;19253 -1;25818 -1;26262 -1;25834 -1;26278 -1;28932 -1;30388 -1;20847 -1;20910 -1;30560 -1;30695 -1;30573 -1;30701 -1;36904 -1;36959 -1;34920 -1;35038 -1;37108 -1;37196 -1;37122 -1;37203 -1;37503 -1;37540 -1;35716 -1;35815 -1;37639 -1;37690 -1;37643 -1;37694 -1;37746 -1;37811 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08448 B09984.33;18852 B09984.67;19253 B09984.35;25818 B09984.5;26262 B09984.6;25834 B09984.36;26278 B09984.37;28932 B09984.7;30388 B09984.8;20847 B09984.38;20910 B09984.39;30560 B09984.13;30695 B09984.14;30573 B09984.40;30701 B09984.41;36904 B09984.15;36959 B09984.16;34920 B09984.103;35038 B09984.43;37108 B09984.64;37196 B09984.22;37122 B09984.102;37203 B09984.45;37503 B09984.65;37540 B09984.24;35716 B09984.46;35815 B09984.47;37639 B09984.105;37690 B09984.104;37643 B09984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses3 row3 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 3 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (1090145) 33554432, degreeTerms% "08445 1;08447 -1;18880 -1;19287 -1;25900 -1;26362 -1;25916 -1;26378 -1;30476 -1;30623 -1;20847 -1;20910 -1;30560 -1;30695 -1;30573 -1;30701 -1;36904 -1;36959 -1;34954 -1;35080 -1;37307 -1;37385 -1;37314 -1;37392 -1;37568 -1;37599 -1;35716 -1;35815 -1;37639 -1;37690 -1;37643 -1;37694 -1;37746 -1;37811 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08447 B09984.33;18880 B09984.50;19287 B09984.51;25900 B09984.9;26362 B09984.10;25916 B09984.52;26378 B09984.53;30476 B09984.11;30623 B09984.12;20847 B09984.38;20910 B09984.39;30560 B09984.13;30695 B09984.14;30573 B09984.40;30701 B09984.41;36904 B09984.15;36959 B09984.16;34954 B09984.54;35080 B09984.55;37307 B09984.25;37385 B09984.26;37314 B09984.56;37392 B09984.57;37568 B09984.27;37599 B09984.28;35716 B09984.46;35815 B09984.47;37639 B09984.105;37690 B09984.104;37643 B09984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses4 row4 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 4 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (1, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08445 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (-401507) 16777216, degreeTerms% "08445 1;08446 -1;28084 -1;32534 -1;28666 -1;32730 -1;28695 -1;32754 -1;29925 -1;33854 -1;34920 -1;35038 -1;37108 -1;37196 -1;37122 -1;37203 -1;37503 -1;37540 -1;34954 -1;35080 -1;37307 -1;37385 -1;37314 -1;37392 -1;37568 -1;37599 -1;35716 -1;35815 -1;37639 -1;37690 -1;37643 -1;37694 -1;37746 -1;37811 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08446 B09984.33;28084 B09984.58;32534 B09984.59;28666 B09984.17;32730 B09984.18;28695 B09984.60;32754 B09984.61;29925 B09984.19;33854 B09984.20;34920 B09984.103;35038 B09984.43;37108 B09984.64;37196 B09984.22;37122 B09984.102;37203 B09984.45;37503 B09984.65;37540 B09984.24;34954 B09984.54;35080 B09984.55;37307 B09984.25;37385 B09984.26;37314 B09984.56;37392 B09984.57;37568 B09984.27;37599 B09984.28;35716 B09984.46;35815 B09984.47;37639 B09984.105;37690 B09984.104;37643 B09984.48;37694 B09984.49;37746 B09984.31;37811 B09984.32"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses5 row5 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 5 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-1107151) 33554432, degreeTerms% "03150 1;03152 -1;08457 -1;10521 -2;11549 -1;11006 -1;13856 -2;14347 -1;11255 -1;14849 -2;15212 -1;11797 -1;15469 -2;15654 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03152 B09984.68;08457 B09984.69;10521 B09984.70;10521 B09984.71;11549 B09984.72;11006 B09984.73;13856 B09984.74;13856 B09984.75;14347 B09984.76;11255 B09984.77;14849 B09984.78;14849 B09984.79;15212 B09984.80;11797 B09984.81;15469 B09984.106;15469 B09984.83;15654 B09984.84"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses6 row6 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 3 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (-814491) 67108864, degreeTerms% "03150 1;03159 -1;06685 -1;10521 -1;08087 -1;11549 -1;10442 -1;13856 -1;11502 -1;14347 -1;12910 -1;14849 -1;14508 -1;15212 -1;14690 -1;15469 -1;15153 -1;15654 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03159 B09984.107;06685 B09984.85;08087 B09984.86;10442 B09984.87;11502 B09984.88;10521 B09984.70;11549 B09984.72;13856 B09984.74;14347 B09984.76;12910 B09984.89;14508 B09984.90;14690 B09984.108;15153 B09984.92;14849 B09984.78;15212 B09984.80;15469 B09984.106;15654 B09984.84"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses7 row7 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 0 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def row8 : WeightedRow := ⟨mkRat (-814491) 67108864, degreeTerms% "03150 1;03159 -1;06685 -1;10521 -1;08087 -1;11549 -1;10442 -1;13856 -1;11502 -1;14347 -1;12910 -1;14849 -1;14508 -1;15212 -1;14690 -1;15469 -1;15153 -1;15654 -1"⟩

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  rowOK7 H w D hD

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (1010379) 67108864, degreeTerms% "03150 1;03155 -1;08347 -1;11006 -1;10442 -2;13856 -2;11502 -1;14347 -1;11125 -1;11797 -1;14690 -2;15469 -2;15153 -1;15654 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03155 B09984.68;08347 B09984.97;10442 B09984.87;10442 B09984.94;11502 B09984.88;11006 B09984.73;13856 B09984.74;13856 B09984.75;14347 B09984.76;11125 B09984.98;14690 B09984.108;14690 B09984.96;15153 B09984.92;11797 B09984.81;15469 B09984.106;15469 B09984.83;15654 B09984.84"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses9 row9 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 2 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 2), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03150 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (16911) 16777216, degreeTerms% "03150 1;03151 -1;09164 -1;11255 -1;12910 -2;14849 -2;14508 -1;15212 -1;11125 -1;11797 -1;14690 -2;15469 -2;15153 -1;15654 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03151 B09984.68;09164 B09984.99;12910 B09984.89;12910 B09984.95;14508 B09984.90;11125 B09984.98;14690 B09984.108;14690 B09984.96;15153 B09984.92;11255 B09984.77;14849 B09984.78;14849 B09984.79;15212 B09984.80;11797 B09984.81;15469 B09984.106;15469 B09984.83;15654 B09984.84"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-1458893) 67108864, degreeTerms% "08452 1;08457 -1;17716 -1;19186 -2;20877 -1;19251 -1;26264 -2;30389 -1;19292 -1;26371 -2;30628 -1;20909 -1;30694 -2;36960 -1;32535 -1;32732 -2;33855 -1;35037 -1;37197 -2;37541 -1;35084 -1;37390 -2;37600 -1;35813 -1;37690 -2;37812 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08457 B09984.33;17716 B09984.62;19186 B09984.2;19186 B09984.63;20877 B09984.4;19251 B09984.35;26264 B09984.6;26264 B09984.37;30389 B09984.8;19292 B09984.51;26371 B09984.10;26371 B09984.53;30628 B09984.12;20909 B09984.39;30694 B09984.14;30694 B09984.41;36960 B09984.16;32535 B09984.59;32732 B09984.18;32732 B09984.61;33855 B09984.20;35037 B09984.43;37197 B09984.22;37197 B09984.45;37541 B09984.24;35084 B09984.55;37390 B09984.26;37390 B09984.57;37600 B09984.100;35813 B09984.47;37690 B09984.30;37690 B09984.49;37812 B09984.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses11 row11 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 0 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-29245) 67108864, degreeTerms% "08452 1;08456 -1;18482 -1;19186 -1;20372 -1;20877 -1;25820 -1;26264 -1;28933 -1;30389 -1;25909 -1;26371 -1;30482 -1;30628 -1;30559 -1;30694 -1;36905 -1;36960 -1;28668 -1;32732 -1;29926 -1;33855 -1;37109 -1;37197 -1;37504 -1;37541 -1;37312 -1;37390 -1;37569 -1;37600 -1;37639 -1;37690 -1;37747 -1;37812 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08456 B09984.0;18482 B09984.1;19186 B09984.2;20372 B09984.3;20877 B09984.4;25820 B09984.5;26264 B09984.6;28933 B09984.7;30389 B09984.8;25909 B09984.9;26371 B09984.10;30482 B09984.11;30628 B09984.12;30559 B09984.13;30694 B09984.14;36905 B09984.15;36960 B09984.16;28668 B09984.17;32732 B09984.18;29926 B09984.19;33855 B09984.20;37109 B09984.64;37197 B09984.22;37504 B09984.65;37541 B09984.24;37312 B09984.25;37390 B09984.26;37569 B09984.101;37600 B09984.100;37639 B09984.29;37690 B09984.30;37747 B09984.31;37812 B09984.32"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 1 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def row13 : WeightedRow := ⟨mkRat (-29245) 67108864, degreeTerms% "08452 1;08456 -1;18482 -1;19186 -1;20372 -1;20877 -1;25820 -1;26264 -1;28933 -1;30389 -1;25909 -1;26371 -1;30482 -1;30628 -1;30559 -1;30694 -1;36905 -1;36960 -1;28668 -1;32732 -1;29926 -1;33855 -1;37109 -1;37197 -1;37504 -1;37541 -1;37312 -1;37390 -1;37569 -1;37600 -1;37639 -1;37690 -1;37747 -1;37812 -1"⟩

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  rowOK12 H w D hD

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-309575) 16777216, degreeTerms% "08452 1;08455 -1;18847 -1;19251 -1;25820 -2;26264 -2;28933 -1;30389 -1;20845 -1;20909 -1;30559 -2;30694 -2;36905 -1;36960 -1;34917 -1;35037 -1;37109 -2;37197 -2;37504 -1;37541 -1;35714 -1;35813 -1;37639 -2;37690 -2;37747 -1;37812 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08455 B09984.33;18847 B09984.67;19251 B09984.35;25820 B09984.5;26264 B09984.6;25820 B09984.36;26264 B09984.37;28933 B09984.7;30389 B09984.8;20845 B09984.38;20909 B09984.39;30559 B09984.13;30694 B09984.14;30559 B09984.40;30694 B09984.41;36905 B09984.15;36960 B09984.16;34917 B09984.103;35037 B09984.43;37109 B09984.64;37197 B09984.22;37109 B09984.102;37197 B09984.45;37504 B09984.65;37541 B09984.24;35714 B09984.46;35813 B09984.47;37639 B09984.29;37690 B09984.30;37639 B09984.48;37690 B09984.49;37747 B09984.31;37812 B09984.32"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 3 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-90109) 4194304, degreeTerms% "08452 1;08454 -1;18885 -1;19292 -1;25909 -2;26371 -2;30482 -1;30628 -1;20845 -1;20909 -1;30559 -2;30694 -2;36905 -1;36960 -1;34958 -1;35084 -1;37312 -2;37390 -2;37569 -1;37600 -1;35714 -1;35813 -1;37639 -2;37690 -2;37747 -1;37812 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08454 B09984.33;18885 B09984.50;19292 B09984.51;25909 B09984.9;26371 B09984.10;25909 B09984.52;26371 B09984.53;30482 B09984.11;30628 B09984.12;20845 B09984.38;20909 B09984.39;30559 B09984.13;30694 B09984.14;30559 B09984.40;30694 B09984.41;36905 B09984.15;36960 B09984.16;34958 B09984.54;35084 B09984.55;37312 B09984.25;37390 B09984.26;37312 B09984.56;37390 B09984.57;37569 B09984.101;37600 B09984.100;35714 B09984.46;35813 B09984.47;37639 B09984.29;37690 B09984.30;37639 B09984.48;37690 B09984.49;37747 B09984.31;37812 B09984.32"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10016
end

section
namespace EN.Certificate.ReplayDegreeRows.Rows10032

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

noncomputable def pattern0 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 3), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08452 (by decide +kernel))

noncomputable def row0 : WeightedRow := ⟨mkRat (-936633) 33554432, degreeTerms% "08452 1;08453 -1;28085 -1;32535 -1;28668 -2;32732 -2;29926 -1;33855 -1;34917 -1;35037 -1;37109 -2;37197 -2;37504 -1;37541 -1;34958 -1;35084 -1;37312 -2;37390 -2;37569 -1;37600 -1;35714 -1;35813 -1;37639 -2;37690 -2;37747 -1;37812 -1"⟩

noncomputable def witnesses0 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08453 B09984.33;28085 B09984.58;32535 B09984.59;28668 B09984.17;32732 B09984.18;28668 B09984.60;32732 B09984.61;29926 B09984.19;33855 B09984.20;34917 B09984.103;35037 B09984.43;37109 B09984.64;37197 B09984.22;37109 B09984.102;37197 B09984.45;37504 B09984.65;37541 B09984.24;34958 B09984.54;35084 B09984.55;37312 B09984.25;37390 B09984.26;37312 B09984.56;37390 B09984.57;37569 B09984.101;37600 B09984.100;35714 B09984.46;35813 B09984.47;37639 B09984.29;37690 B09984.30;37639 B09984.48;37690 B09984.49;37747 B09984.31;37812 B09984.32"

theorem sizeOK0 : size pattern0 ≤ 6 := by decide +kernel

theorem witnessOK0 :
    degreeRowCachedMasksOK pattern0 sizeOK0 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses0 row0 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK0 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row0.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern0 sizeOK0 5 row0
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK0)

noncomputable def pattern1 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

noncomputable def row1 : WeightedRow := ⟨mkRat (-2782313) 67108864, degreeTerms% "03179 1;03181 -1;08464 -1;10528 -1;10570 -1;11560 -1;11045 -1;13870 -1;13942 -1;14357 -1;11229 -1;14842 -1;14771 -1;15217 -1;11820 -1;15483 -1;15498 -1;15665 -1"⟩

noncomputable def witnesses1 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03181 B09984.68;08464 B09984.69;10528 B09984.70;10570 B09984.71;11560 B09984.72;11045 B09984.73;13870 B09984.74;13942 B09984.75;14357 B09984.76;11229 B09984.109;14842 B09984.78;14771 B09984.79;15217 B09984.80;11820 B09984.81;15483 B09984.82;15498 B09984.110;15665 B09984.84"

theorem sizeOK1 : size pattern1 ≤ 6 := by decide +kernel

theorem witnessOK1 :
    degreeRowCachedMasksOK pattern1 sizeOK1 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses1 row1 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK1 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row1.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern1 sizeOK1 3 row1
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK1)

noncomputable def pattern2 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

noncomputable def row2 : WeightedRow := ⟨mkRat (-115493) 8388608, degreeTerms% "03179 1;03193 -1;06699 -1;10528 -1;08097 -1;11560 -1;10470 -1;13870 -1;11514 -1;14357 -1;12896 -1;14842 -1;14513 -1;15217 -1;14710 -1;15483 -1;15163 -1;15665 -1"⟩

noncomputable def witnesses2 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03193 B09984.68;06699 B09984.85;08097 B09984.86;10470 B09984.87;11514 B09984.88;10528 B09984.70;11560 B09984.72;13870 B09984.74;14357 B09984.76;12896 B09984.89;14513 B09984.90;14710 B09984.91;15163 B09984.92;14842 B09984.78;15217 B09984.80;15483 B09984.82;15665 B09984.84"

theorem sizeOK2 : size pattern2 ≤ 6 := by decide +kernel

theorem witnessOK2 :
    degreeRowCachedMasksOK pattern2 sizeOK2 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses2 row2 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK2 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row2.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern2 sizeOK2 0 row2
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK2)

noncomputable def pattern3 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

noncomputable def row3 : WeightedRow := ⟨mkRat (-534863) 33554432, degreeTerms% "03179 1;03188 -1;06725 -1;10570 -1;08097 -1;11560 -1;10547 -1;13942 -1;11514 -1;14357 -1;12863 -1;14771 -1;14513 -1;15217 -1;14742 -1;15498 -1;15163 -1;15665 -1"⟩

noncomputable def witnesses3 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03188 B09984.68;06725 B09984.93;08097 B09984.86;10547 B09984.94;11514 B09984.88;10570 B09984.71;11560 B09984.72;13942 B09984.75;14357 B09984.76;12863 B09984.95;14513 B09984.90;14742 B09984.111;15163 B09984.92;14771 B09984.79;15217 B09984.80;15498 B09984.110;15665 B09984.84"

theorem sizeOK3 : size pattern3 ≤ 6 := by decide +kernel

theorem witnessOK3 :
    degreeRowCachedMasksOK pattern3 sizeOK3 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses3 row3 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK3 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row3.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern3 sizeOK3 1 row3
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK3)

noncomputable def pattern4 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

noncomputable def row4 : WeightedRow := ⟨mkRat (-4750203) 67108864, degreeTerms% "03179 1;03184 -1;08388 -1;11045 -1;10470 -1;13870 -1;10547 -1;13942 -1;11514 -1;14357 -1;11146 -1;11820 -1;14710 -1;15483 -1;14742 -1;15498 -1;15163 -1;15665 -1"⟩

noncomputable def witnesses4 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03184 B09984.68;08388 B09984.97;10470 B09984.87;10547 B09984.94;11514 B09984.88;11045 B09984.73;13870 B09984.74;13942 B09984.75;14357 B09984.76;11146 B09984.98;14710 B09984.91;14742 B09984.111;15163 B09984.92;11820 B09984.81;15483 B09984.82;15498 B09984.110;15665 B09984.84"

theorem sizeOK4 : size pattern4 ≤ 6 := by decide +kernel

theorem witnessOK4 :
    degreeRowCachedMasksOK pattern4 sizeOK4 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses4 row4 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK4 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row4.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern4 sizeOK4 2 row4
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK4)

noncomputable def pattern5 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 2), (1, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03179 (by decide +kernel))

noncomputable def row5 : WeightedRow := ⟨mkRat (9841) 8388608, degreeTerms% "03179 1;03180 -1;09122 -1;11229 -1;12896 -1;14842 -1;12863 -1;14771 -1;14513 -1;15217 -1;11146 -1;11820 -1;14710 -1;15483 -1;14742 -1;15498 -1;15163 -1;15665 -1"⟩

noncomputable def witnesses5 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03180 B09984.68;09122 B09984.112;12896 B09984.89;12863 B09984.95;14513 B09984.90;11146 B09984.98;14710 B09984.91;14742 B09984.111;15163 B09984.92;11229 B09984.109;14842 B09984.78;14771 B09984.79;15217 B09984.80;11820 B09984.81;15483 B09984.82;15498 B09984.110;15665 B09984.84"

theorem sizeOK5 : size pattern5 ≤ 6 := by decide +kernel

theorem witnessOK5 :
    degreeRowCachedMasksOK pattern5 sizeOK5 4 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex4 witnesses5 row5 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK5 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row5.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern5 sizeOK5 4 row5
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK5)

noncomputable def pattern6 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

noncomputable def row6 : WeightedRow := ⟨mkRat (-2194451) 33554432, degreeTerms% "08458 1;08464 -1;17717 -1;19187 -1;19190 -1;20879 -1;19254 -1;26266 -1;26269 -1;30391 -1;19288 -1;26369 -1;26366 -1;30625 -1;20911 -1;30697 -1;30700 -1;36961 -1;32536 -1;32733 -1;32740 -1;33856 -1;35039 -1;37198 -1;37200 -1;37542 -1;35081 -1;37389 -1;37387 -1;37601 -1;35816 -1;37691 -1;37693 -1;37813 -1"⟩

noncomputable def witnesses6 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08464 B09984.33;17717 B09984.62;19187 B09984.2;19190 B09984.63;20879 B09984.4;19254 B09984.35;26266 B09984.6;26269 B09984.37;30391 B09984.8;19288 B09984.113;26369 B09984.10;26366 B09984.53;30625 B09984.114;20911 B09984.39;30697 B09984.14;30700 B09984.41;36961 B09984.16;32536 B09984.59;32733 B09984.18;32740 B09984.61;33856 B09984.20;35039 B09984.43;37198 B09984.22;37200 B09984.45;37542 B09984.24;35081 B09984.115;37389 B09984.26;37387 B09984.57;37601 B09984.116;35816 B09984.47;37691 B09984.30;37693 B09984.49;37813 B09984.32"

theorem sizeOK6 : size pattern6 ≤ 6 := by decide +kernel

theorem witnessOK6 :
    degreeRowCachedMasksOK pattern6 sizeOK6 0 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex0 witnesses6 row6 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK6 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row6.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern6 sizeOK6 0 row6
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK6)

noncomputable def pattern7 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

noncomputable def row7 : WeightedRow := ⟨mkRat (1163175) 67108864, degreeTerms% "08458 1;08463 -1;18483 -1;19187 -1;20373 -1;20879 -1;25822 -1;26266 -1;28935 -1;30391 -1;25907 -1;26369 -1;30479 -1;30625 -1;30562 -1;30697 -1;36906 -1;36961 -1;28669 -1;32733 -1;29927 -1;33856 -1;37110 -1;37198 -1;37505 -1;37542 -1;37311 -1;37389 -1;37570 -1;37601 -1;37640 -1;37691 -1;37748 -1;37813 -1"⟩

noncomputable def witnesses7 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08463 B09984.33;18483 B09984.1;19187 B09984.2;20373 B09984.3;20879 B09984.4;25822 B09984.5;26266 B09984.6;28935 B09984.7;30391 B09984.8;25907 B09984.9;26369 B09984.10;30479 B09984.117;30625 B09984.114;30562 B09984.13;30697 B09984.14;36906 B09984.15;36961 B09984.16;28669 B09984.17;32733 B09984.18;29927 B09984.19;33856 B09984.20;37110 B09984.64;37198 B09984.22;37505 B09984.65;37542 B09984.24;37311 B09984.25;37389 B09984.26;37570 B09984.118;37601 B09984.116;37640 B09984.29;37691 B09984.30;37748 B09984.31;37813 B09984.32"

theorem sizeOK7 : size pattern7 ≤ 6 := by decide +kernel

theorem witnessOK7 :
    degreeRowCachedMasksOK pattern7 sizeOK7 1 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex1 witnesses7 row7 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK7 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row7.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern7 sizeOK7 1 row7
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK7)

noncomputable def pattern8 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

noncomputable def row8 : WeightedRow := ⟨mkRat (-2307327) 67108864, degreeTerms% "08458 1;08462 -1;18489 -1;19190 -1;20373 -1;20879 -1;25825 -1;26269 -1;28935 -1;30391 -1;25904 -1;26366 -1;30479 -1;30625 -1;30571 -1;30700 -1;36906 -1;36961 -1;28683 -1;32740 -1;29927 -1;33856 -1;37116 -1;37200 -1;37505 -1;37542 -1;37309 -1;37387 -1;37570 -1;37601 -1;37642 -1;37693 -1;37748 -1;37813 -1"⟩

noncomputable def witnesses8 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08462 B09984.33;18489 B09984.66;19190 B09984.63;20373 B09984.3;20879 B09984.4;25825 B09984.36;26269 B09984.37;28935 B09984.7;30391 B09984.8;25904 B09984.52;26366 B09984.53;30479 B09984.117;30625 B09984.114;30571 B09984.40;30700 B09984.41;36906 B09984.15;36961 B09984.16;28683 B09984.60;32740 B09984.61;29927 B09984.19;33856 B09984.20;37116 B09984.102;37200 B09984.45;37505 B09984.65;37542 B09984.24;37309 B09984.56;37387 B09984.57;37570 B09984.118;37601 B09984.116;37642 B09984.48;37693 B09984.49;37748 B09984.31;37813 B09984.32"

theorem sizeOK8 : size pattern8 ≤ 6 := by decide +kernel

theorem witnessOK8 :
    degreeRowCachedMasksOK pattern8 sizeOK8 2 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex2 witnesses8 row8 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK8 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row8.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern8 sizeOK8 2 row8
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK8)

noncomputable def pattern9 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

noncomputable def row9 : WeightedRow := ⟨mkRat (-7957375) 67108864, degreeTerms% "08458 1;08461 -1;18853 -1;19254 -1;25822 -1;26266 -1;25825 -1;26269 -1;28935 -1;30391 -1;20848 -1;20911 -1;30562 -1;30697 -1;30571 -1;30700 -1;36906 -1;36961 -1;34921 -1;35039 -1;37110 -1;37198 -1;37116 -1;37200 -1;37505 -1;37542 -1;35717 -1;35816 -1;37640 -1;37691 -1;37642 -1;37693 -1;37748 -1;37813 -1"⟩

noncomputable def witnesses9 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08461 B09984.33;18853 B09984.67;19254 B09984.35;25822 B09984.5;26266 B09984.6;25825 B09984.36;26269 B09984.37;28935 B09984.7;30391 B09984.8;20848 B09984.38;20911 B09984.39;30562 B09984.13;30697 B09984.14;30571 B09984.40;30700 B09984.41;36906 B09984.15;36961 B09984.16;34921 B09984.103;35039 B09984.43;37110 B09984.64;37198 B09984.22;37116 B09984.102;37200 B09984.45;37505 B09984.65;37542 B09984.24;35717 B09984.46;35816 B09984.47;37640 B09984.29;37691 B09984.30;37642 B09984.48;37693 B09984.49;37748 B09984.31;37813 B09984.32"

theorem sizeOK9 : size pattern9 ≤ 6 := by decide +kernel

theorem witnessOK9 :
    degreeRowCachedMasksOK pattern9 sizeOK9 3 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex3 witnesses9 row9 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK9 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row9.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern9 sizeOK9 3 row9
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK9)

noncomputable def pattern10 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

noncomputable def row10 : WeightedRow := ⟨mkRat (125139) 16777216, degreeTerms% "08458 1;08460 -1;18881 -1;19288 -1;25907 -1;26369 -1;25904 -1;26366 -1;30479 -1;30625 -1;20848 -1;20911 -1;30562 -1;30697 -1;30571 -1;30700 -1;36906 -1;36961 -1;34955 -1;35081 -1;37311 -1;37389 -1;37309 -1;37387 -1;37570 -1;37601 -1;35717 -1;35816 -1;37640 -1;37691 -1;37642 -1;37693 -1;37748 -1;37813 -1"⟩

noncomputable def witnesses10 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08460 B09984.33;18881 B09984.119;19288 B09984.113;25907 B09984.9;26369 B09984.10;25904 B09984.52;26366 B09984.53;30479 B09984.117;30625 B09984.114;20848 B09984.38;20911 B09984.39;30562 B09984.13;30697 B09984.14;30571 B09984.40;30700 B09984.41;36906 B09984.15;36961 B09984.16;34955 B09984.120;35081 B09984.115;37311 B09984.25;37389 B09984.26;37309 B09984.56;37387 B09984.57;37570 B09984.118;37601 B09984.116;35717 B09984.46;35816 B09984.47;37640 B09984.29;37691 B09984.30;37642 B09984.48;37693 B09984.49;37748 B09984.31;37813 B09984.32"

theorem sizeOK10 : size pattern10 ≤ 6 := by decide +kernel

theorem witnessOK10 :
    degreeRowCachedMasksOK pattern10 sizeOK10 4 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex4 witnesses10 row10 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK10 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row10.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern10 sizeOK10 4 row10
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK10)

noncomputable def pattern11 : Pattern :=
  DegreeReuse.fromVerified 4 ⟨1751, (1, 3), (2, 4), #[0, 0, 0, 0, 0, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v08458 (by decide +kernel))

noncomputable def row11 : WeightedRow := ⟨mkRat (-996025) 16777216, degreeTerms% "08458 1;08459 -1;28086 -1;32536 -1;28669 -1;32733 -1;28683 -1;32740 -1;29927 -1;33856 -1;34921 -1;35039 -1;37110 -1;37198 -1;37116 -1;37200 -1;37505 -1;37542 -1;34955 -1;35081 -1;37311 -1;37389 -1;37309 -1;37387 -1;37570 -1;37601 -1;35717 -1;35816 -1;37640 -1;37691 -1;37642 -1;37693 -1;37748 -1;37813 -1"⟩

noncomputable def witnesses11 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "08459 B09984.33;28086 B09984.58;32536 B09984.59;28669 B09984.17;32733 B09984.18;28683 B09984.60;32740 B09984.61;29927 B09984.19;33856 B09984.20;34921 B09984.103;35039 B09984.43;37110 B09984.64;37198 B09984.22;37116 B09984.102;37200 B09984.45;37505 B09984.65;37542 B09984.24;34955 B09984.120;35081 B09984.115;37311 B09984.25;37389 B09984.26;37309 B09984.56;37387 B09984.57;37570 B09984.118;37601 B09984.116;35717 B09984.46;35816 B09984.47;37640 B09984.29;37691 B09984.30;37642 B09984.48;37693 B09984.49;37748 B09984.31;37813 B09984.32"

theorem sizeOK11 : size pattern11 ≤ 6 := by decide +kernel

theorem witnessOK11 :
    degreeRowCachedMasksOK pattern11 sizeOK11 5 EN.Certificate.ReplayDegreeMaskRows.Size6Mask01751.vertex5 witnesses11 row11 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK11 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row11.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern11 sizeOK11 5 row11
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK11)

noncomputable def pattern12 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

noncomputable def row12 : WeightedRow := ⟨mkRat (-1513381) 33554432, degreeTerms% "03221 1;03223 -1;08471 -1;10535 -1;10724 -1;11580 -1;11070 -1;13936 -1;14009 -1;14376 -1;11202 -1;14725 -1;14861 -1;15201 -1;11826 -1;15487 -1;15508 -1;15679 -1"⟩

noncomputable def witnesses12 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03223 B09984.68;08471 B09984.69;10535 B09984.70;10724 B09984.71;11580 B09984.72;11070 B09984.73;13936 B09984.74;14009 B09984.75;14376 B09984.76;11202 B09984.77;14725 B09984.78;14861 B09984.79;15201 B09984.121;11826 B09984.81;15487 B09984.82;15508 B09984.110;15679 B09984.84"

theorem sizeOK12 : size pattern12 ≤ 6 := by decide +kernel

theorem witnessOK12 :
    degreeRowCachedMasksOK pattern12 sizeOK12 3 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex3 witnesses12 row12 = true := by
  apply DegreeReuse.ordered_sound
  decide +kernel

theorem rowOK12 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row12.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern12 sizeOK12 3 row12
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK12)

noncomputable def pattern13 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

noncomputable def row13 : WeightedRow := ⟨mkRat (-578347) 33554432, degreeTerms% "03221 1;03231 -1;06713 -1;10535 -1;08110 -1;11580 -1;10533 -1;13936 -1;11579 -1;14376 -1;12832 -1;14725 -1;14493 -1;15201 -1;14721 -1;15487 -1;15198 -1;15679 -1"⟩

noncomputable def witnesses13 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03231 B09984.68;06713 B09984.85;08110 B09984.86;10533 B09984.87;11579 B09984.88;10535 B09984.70;11580 B09984.72;13936 B09984.74;14376 B09984.76;12832 B09984.89;14493 B09984.122;14721 B09984.91;15198 B09984.92;14725 B09984.78;15201 B09984.121;15487 B09984.82;15679 B09984.84"

theorem sizeOK13 : size pattern13 ≤ 6 := by decide +kernel

theorem witnessOK13 :
    degreeRowCachedMasksOK pattern13 sizeOK13 0 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex0 witnesses13 row13 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK13 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row13.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern13 sizeOK13 0 row13
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK13)

noncomputable def pattern14 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

noncomputable def row14 : WeightedRow := ⟨mkRat (-2612927) 67108864, degreeTerms% "03221 1;03227 -1;06796 -1;10724 -1;08110 -1;11580 -1;10722 -1;14009 -1;11579 -1;14376 -1;12962 -1;14861 -1;14493 -1;15201 -1;14859 -1;15508 -1;15198 -1;15679 -1"⟩

noncomputable def witnesses14 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03227 B09984.68;06796 B09984.93;08110 B09984.86;10722 B09984.94;11579 B09984.88;10724 B09984.71;11580 B09984.72;14009 B09984.75;14376 B09984.76;12962 B09984.95;14493 B09984.122;14859 B09984.111;15198 B09984.92;14861 B09984.79;15201 B09984.121;15508 B09984.110;15679 B09984.84"

theorem sizeOK14 : size pattern14 ≤ 6 := by decide +kernel

theorem witnessOK14 :
    degreeRowCachedMasksOK pattern14 sizeOK14 1 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex1 witnesses14 row14 = true := by
  apply DegreeReuse.checkMasks_sound
  decide +kernel

theorem rowOK14 {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (w : Edge H → ℝ) (D : ℕ) (hD : 0 < D) :
    evaluate (rowTable row14.terms) (fun K => tK K H w D) = 0 :=
  replayDegreeOK_zero H w D hD pattern14 sizeOK14 1 row14
    (replayDegreeOK_of_cachedMasks _ _ _ _ _ _ witnessOK14)

noncomputable def pattern15 : Pattern :=
  DegreeReuse.fromVerified 3 ⟨254, (0, 4), (0, 4), #[0, 0, 0, 1, 0]⟩
    (DegreeReuse.valid_of_verified _ EN.Certificate.SharedKeys.v03221 (by decide +kernel))

noncomputable def row15 : WeightedRow := ⟨mkRat (-3580461) 67108864, degreeTerms% "03221 1;03224 -1;08468 -1;11070 -1;10533 -1;13936 -1;10722 -1;14009 -1;11579 -1;14376 -1;11200 -1;11826 -1;14721 -1;15487 -1;14859 -1;15508 -1;15198 -1;15679 -1"⟩

noncomputable def witnesses15 : List (VerifiedReplayKey × CheckedMaskMove) := degreeWitnesses% "03224 B09984.68;08468 B09984.97;10533 B09984.87;10722 B09984.94;11579 B09984.88;11070 B09984.73;13936 B09984.74;14009 B09984.75;14376 B09984.76;11200 B09984.98;14721 B09984.91;14859 B09984.111;15198 B09984.92;11826 B09984.81;15487 B09984.82;15508 B09984.110;15679 B09984.84"

theorem sizeOK15 : size pattern15 ≤ 6 := by decide +kernel

theorem witnessOK15 :
    degreeRowCachedMasksOK pattern15 sizeOK15 2 EN.Certificate.ReplayDegreeMaskRows.Size5Mask00254.vertex2 witnesses15 row15 = true := by
  apply DegreeReuse.checkMasks_sound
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

end EN.Certificate.ReplayDegreeRows.Rows10032
end
