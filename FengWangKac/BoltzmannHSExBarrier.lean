import FengWangKac.BoltzmannHSExDerivative

/-! # A decreasing Gaussian exponent absorbs the singular moment production -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Exponential
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a a₀ A L B K M R T r s d δ ε τ γ l D ν₀ Λ α : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ}

theorem barrier {H : ℝ → ℝ} (hc : ContinuousOn H (Icc 0 τ)) (h₀ : H 0 < K)
    (hd : ∀ t ∈ Ioo 0 τ, H t < K → ∃ d ≤ (0:ℝ), HasDerivAt H d t) :
    ∀ t ∈ Icc 0 τ, H t < K := by
  intro t ht
  by_contra! h
  let S := Icc (0:ℝ) τ ∩ H ⁻¹' Ici K
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨r,hr,hl⟩ := hS.exists_isLeast ⟨t,ht,h⟩
  have hh (s) (hs : s ∈ interior (Icc (0:ℝ) r)) : ∃ d ≤ (0:ℝ), HasDerivAt H d s := by
    rw [interior_Icc] at hs
    have hs' : s ∈ Ioo 0 τ := ⟨hs.1,hs.2.trans_le hr.1.2⟩
    exact hd s hs' (lt_of_not_ge fun hk =>
      hs.2.not_ge (hl (show s ∈ S from ⟨Ioo_subset_Icc_self hs',hk⟩)))
  have hm := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (hc.mono (Icc_subset_Icc_right hr.1.2))
    (fun s hs => (hh s hs).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun s hs => (hh s hs).choose_spec.2.deriv.trans_le (hh s hs).choose_spec.1)
  exact h₀.not_ge ((show K ≤ H r from hr.2).trans
    (hm (left_mem_Icc.mpr hr.1.1) (right_mem_Icc.mpr hr.1.1) hr.1.1))

def penalty (b : Angular) (γ B K : ℝ) := 1 + b.betaTwo * |2*K + radialCost γ B|

theorem penalty_pos (b : Angular) (γ B K : ℝ) : 0 < penalty b γ B K :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg b.second_pos.le (abs_nonneg _))

theorem production_reserve (hf : LogSlice f c C a₀ A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hB : Expected volume (fun w => f w^3) B) (ha : 0 ≤ a)
    (hK : mean (N+2) a f ≤ K) :
    production N a b γ f ≤ penalty b γ B K * a^2 * reserve (N+1) a f := by
  have hm := (mean_mono hf ha (by omega : N ≤ N+2)).trans hK
  have hp : b.betaTwo * pressure N a γ f B ≤ penalty b γ B K := by
    unfold penalty
    refine (mul_le_mul_of_nonneg_left ((show pressure N a γ f B ≤ 2*K + radialCost γ B by
      unfold pressure
      linarith only [hm]).trans (le_abs_self _)) b.second_pos.le).trans ?_
    exact le_add_of_nonneg_left zero_le_one
  refine (production_bound hf hb hγ hB N ha).trans (mul_le_mul ?_
    (reserve_mono hf ha (Nat.le_succ N)) (reserve_nonneg hf.density ha _)
    (mul_nonneg (penalty_pos b γ B K).le (sq_nonneg a)))
  linarith only [mul_le_mul_of_nonneg_left hp (sq_nonneg a)]

/-- Solution of the scalar ODE `α' = -D α²`. -/
def cooling (a D t : ℝ) := a / (1 + D*a*t)

theorem cooling_pos (ha : 0 < a) (hD : 0 < D) (ht : 0 ≤ t) :
    0 < cooling a D t := by unfold cooling; positivity

theorem cooling_antitone (ha : 0 < a) (hD : 0 < D) (ht : 0 ≤ t) (hs : t ≤ s) :
    cooling a D s ≤ cooling a D t := by
  exact div_le_div_of_nonneg_left ha.le (by positivity)
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (mul_pos hD ha).le))

theorem cooling_derivative (ha : 0 < a) (hD : 0 < D) (ht : 0 ≤ t) :
    HasDerivAt (cooling a D) (-D * cooling a D t ^ 2) t := by
  have h := (hasDerivAt_const t a).div (((hasDerivAt_id' t).const_mul (D*a)).const_add 1)
    (by positivity : (1 + D*a*t) ≠ 0)
  convert h using 1
  unfold cooling
  rw [div_pow]
  ring

end FengWangKac.Boltzmann.Continuation.Exponential
