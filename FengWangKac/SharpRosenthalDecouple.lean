import FengWangKac.SharpRosenthalCuts

/-!
# The full ordered pair sum from the split estimates
-/

noncomputable section
open MeasureTheory Real Finset

namespace FengWangKac.Sharp.Rosenthal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
  {H : α × α → ℝ} {m r : ℕ} {B : ℝ}

theorem offDiagonal_test (h : Test H) : Test (offDiagonal (m := m) H) :=
  Test.sum univ (u := fun i (X : Fin m → α) => ∑ j ∈ univ.erase i, H (X i,X j))
    fun i => Test.sum _ (u := fun j (X : Fin m → α) => H (X i,X j))
      fun j => h.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

theorem decouple (h : Test H)
    (hb : ∀ s : Finset (Fin m), (∫ X, (splitSum H s X ^ 2)^r ∂law μ m) ≤ B) :
    (∫ X, |offDiagonal H X| ^ (2*r) ∂law μ m) ≤ 4^(2*r) * B := by
  let q := 2*r
  have hq : Even q := even_two_mul _
  let S (s : Finset (Fin m)) (X : Fin m → α) :=
    cutWeight m * (4 * splitSum H s X)^q
  have hs s : Integrable (S s) (law μ m) :=
    ((((Test.const 4).mul (split_test h s)).pow q).integ _).const_mul _
  simp_rw [show 2*r = q from rfl,hq.pow_abs]
  refine (integral_mono ((offDiagonal_test h).pow q |>.integ (law μ m))
    (integrable_finset_sum (cuts m) (fun s _ => hs s)) ?_).trans ?_
  · intro X
    dsimp only
    rw [← cut_identity]
    exact pow_arith_mean_le_arith_mean_pow_of_even (cuts m) (fun _ => cutWeight m)
      (fun s => 4 * splitSum H s X) (fun _ _ => (cutWeight_pos _).le) (cutWeight_sum _) hq
  rw [integral_finset_sum _ (fun s _ => hs s)]
  refine (sum_le_sum (g := fun _ => cutWeight m * (4^q * B)) ?_).trans_eq ?_
  · intro s _
    unfold S
    simp_rw [mul_pow,integral_const_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (cutWeight_pos _).le
    simpa only [q,pow_mul] using hb s
  rw [← sum_mul,cutWeight_sum,one_mul]

end FengWangKac.Sharp.Rosenthal
