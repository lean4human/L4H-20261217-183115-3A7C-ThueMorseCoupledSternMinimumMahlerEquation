-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S1.Recurrence.DingThueMorse.MahlerOrder
import Batteries.Tactic.OpenPrivate


open D5.S1.Recurrence
open DingThueMorseMahler (stern series exhibitingEquation thueMorseOperator)

private theorem stern_eq_upstream (n : ℕ) : stern n = DingThueMorse.stern n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [DingThueMorseMahler.stern, DingThueMorse.stern]
    | succ n =>
      cases n with
      | zero => simp only [DingThueMorseMahler.stern, DingThueMorse.stern]
      | succ m =>
        simp only [DingThueMorseMahler.stern, DingThueMorse.stern]
        by_cases he : (m + 2) % 2 = 0
        · simp only [if_pos he]
          exact ih _ (by omega)
        · simp only [if_neg he]
          let j := (m + 2) / 2
          change stern j + 2 * stern (j + stern j % 2) + 1 =
            DingThueMorse.stern j + 2 *
              DingThueMorse.stern (j + DingThueMorse.stern j % 2) + 1
          have hj : j < m + 2 := by dsimp [j]; omega
          have hs : j + DingThueMorse.stern j % 2 < m + 2 := by dsimp [j]; omega
          rw [ih j hj, ih (j + DingThueMorse.stern j % 2) hs]

private theorem series_eq_upstream : series = DingThueMorse.thueMorseSeries := by
  ext n
  simp [series, DingThueMorse.thueMorseSeries, stern_eq_upstream]

open private operator_last_at_one operator_relation
  from D5.S1.Recurrence.DingThueMorse.MahlerOrder

private theorem thue_morse_operator_eq :
    thueMorseOperator = DingThueMorse.thueMorseOperator := by
  funext i
  rfl

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [series_eq_upstream]
  refine ⟨?_, DingThueMorse.ding_q5_thue_morse⟩
  unfold exhibitingEquation
  rw [thue_morse_operator_eq]
  constructor
  · intro h
    have he := operator_last_at_one
    rw [h, Polynomial.eval_zero] at he
    norm_num at he
  · simpa only [dotProduct, Function.comp_apply, Polynomial.coeToPowerSeries.ringHom_apply]
      using operator_relation
