import Mathlib

open scoped BigOperators Matrix
open Matrix


/-- The natural-valued sequence in Ding's equation (11.3). -/
def DingThueMorseMahler.stern : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    if (n + 2) % 2 = 0 then DingThueMorseMahler.stern ((n + 2) / 2)
    else
      let m := (n + 2) / 2
      DingThueMorseMahler.stern m + 2 * DingThueMorseMahler.stern (m + DingThueMorseMahler.stern m % 2) + 1
termination_by n => n
decreasing_by all_goals omega

noncomputable def DingThueMorseMahler.series : PowerSeries ℚ :=
  PowerSeries.mk fun n => (DingThueMorseMahler.stern n : ℚ)

def DingThueMorseMahler.HasHomogeneousMahlerOrder (f : PowerSeries ℚ) (k : ℕ) : Prop :=
  ∃ p : Fin (k + 1) → Polynomial ℚ, p (Fin.last k) ≠ 0 ∧
    (∑ i : Fin (k + 1), (p i : PowerSeries ℚ) *
      PowerSeries.expand (2 ^ i.val) (pow_ne_zero _ (by decide)) f) = 0

def DingThueMorseMahler.homogeneousMahlerOrders (f : PowerSeries ℚ) : Set ℕ :=
  {k | DingThueMorseMahler.HasHomogeneousMahlerOrder f k}

private def DingThueMorseMahler.evenDigit : Matrix (Fin 5) (Fin 5) ℚ :=
  !![1,0,0,0,0; 0,0,1,0,0; 0,-2,3,0,0;
     -3/2,-3/2,9/2,-1,1/2; -3,0,6,-4,2]

private def DingThueMorseMahler.oddDigit : Matrix (Fin 5) (Fin 5) ℚ :=
  !![0,1,0,0,0; 0,0,0,1,0; 0,0,0,0,1; 0,0,-1,1,1; -3,0,1,3,0]

private def DingThueMorseMahler.transition {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    Matrix (Fin 5) (Fin 5) R :=
  DingThueMorseMahler.evenDigit.map (algebraMap ℚ R) + x • DingThueMorseMahler.oddDigit.map (algebraMap ℚ R)

private def DingThueMorseMahler.constantRow : Fin 5 → ℚ := ![4,0,0,0,0]

private def DingThueMorseMahler.linearRow : Fin 5 → ℚ := ![-3,-3,5,-4,1]

private def DingThueMorseMahler.generator {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) : Fin 5 → R :=
  (algebraMap ℚ R ∘ DingThueMorseMahler.constantRow) + x • (algebraMap ℚ R ∘ DingThueMorseMahler.linearRow)

private def DingThueMorseMahler.outputRow {R : Type*} [Zero R] [One R] : Fin 5 → R := ![1,0,0,0,0]

private def DingThueMorseMahler.observation {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (s : ℕ) → Matrix (Fin (s + 1)) (Fin 5) R
  | 0 => of fun _ => DingThueMorseMahler.outputRow
  | s+1 => of <| Fin.snoc (fun i => DingThueMorseMahler.observation x s i ᵥ* DingThueMorseMahler.transition (x^(2^s))) DingThueMorseMahler.outputRow

private def DingThueMorseMahler.augmented {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) (s : ℕ) :
    Matrix (Fin (s + 2)) (Fin 5) R :=
  of <| Fin.snoc (DingThueMorseMahler.observation x s)
    (DingThueMorseMahler.generator (x ^ (2 ^ s)))
private def DingThueMorseMahler.paddedAugmented {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    Matrix (Fin 6) (Fin 6) R :=
  of fun i => Fin.cons 0 (DingThueMorseMahler.augmented x 4 i)

private noncomputable def DingThueMorseMahler.cofactorRow : Fin 6 → Polynomial ℚ :=
  (DingThueMorseMahler.paddedAugmented (Polynomial.X : Polynomial ℚ)).adjugate 0

/-- The five signed maximal minors attached to the observation rows at level four. -/
noncomputable def DingThueMorseMahler.thueMorseOperator : Fin 5 → Polynomial ℚ :=
  DingThueMorseMahler.cofactorRow ∘ Fin.castSucc

def DingThueMorseMahler.exhibitingEquation (f : PowerSeries ℚ) : Prop :=
  DingThueMorseMahler.thueMorseOperator (Fin.last 4) ≠ 0 ∧
    (∑ i : Fin 5, (DingThueMorseMahler.thueMorseOperator i : PowerSeries ℚ) *
      PowerSeries.expand (2 ^ i.val) (pow_ne_zero _ (by decide)) f) = 0


def wishpool_target_prop : Prop :=
  DingThueMorseMahler.exhibitingEquation DingThueMorseMahler.series ∧
    IsLeast (DingThueMorseMahler.homogeneousMahlerOrders DingThueMorseMahler.series) 4
