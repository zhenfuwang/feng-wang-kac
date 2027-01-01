import FengWangKac.BoltzmannFisherCreationScale

/-! # Instantaneous generation of Fisher information on a stopped interval -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace FisherCreation
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}
open Fisher
variable {c₀ a₀ C₁ A₁ C₂ A₂ I₁ I₂ E₀ E₁ χ₁ τ₁ T₁ α₁ p₁ ρ₁ δ₁ d₂ G₁ : ℝ}
variable {F : ℝ → ℝ}

open UniformScore

/-- No initial information bound enters the estimate. The Gaussian floor and a
single ordinary moment are assumed on the stopped interval. -/
theorem estimate (hb : PowerAngles b β ν₀ (π/2) l D) :
    ∃ n : ℕ, 0 < n ∧ ∀ c₀ A₀ B : ℝ, 0 < c₀ → 0 < A₀ → 0 < B → ∃ K > (0:ℝ),
    ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      VerySoft γ → SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → T ≤ 1 →
      (∀ t ∈ Icc 0 T, ∀ v, bell c₀ A₀ v ≤ u t v) →
      (∀ t ∈ Icc 0 T, moment n (u t) ≤ B) →
      ∀ t ∈ Icc 0 T, t^((8:ℝ)/ν₀)*information (u t) ≤ K := by
  have hν := hb.exponent.1
  obtain ⟨i,hi⟩ := exists_nat_gt (((2*(0+1)+3 : ℕ):ℝ)/ν₀)
  have hk := ((div_lt_iff₀ hν).mp hi).le
  refine ⟨momentIndex (2*(0+1)) i,momentIndex_pos _ _,?_⟩
  intro c₀ A₀ B hc ha hB
  let D₀ := UniformScore.factor c₀ A₀ l ν₀ * 2^3
  have hp : 0 < D₀ := mul_pos (factor_pos hc hb.lower_pos _ _) (by norm_num)
  obtain ⟨r,hr,hR⟩ := small_scale hp hν (by positivity : 0 < 1/(4*(8/ν₀)))
  have hz := remainder_nonneg c₀ A₀ r
  refine ⟨2*UniformScore.remainder c₀ A₀ r*B+1,by positivity,?_⟩
  intro γ Λ T c C a A L u hγ hg hd hu hT hl hm t ht
  have hq : 0 < 8/ν₀ := by positivity
  have h₁ : ContinuousOn (fun t : ℝ => t^(8/ν₀)*information (u t)) (Icc 0 T) :=
    (continuousOn_id.rpow_const (fun _ _ => Or.inr hq.le)).mul
      (Approximation.information_continuous hu)
  obtain ⟨s,hs,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hu.time) h₁
  refine (hmax ht).trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one))
  change s^(8/ν₀)*information (u s) ≤ _
  rcases hs.1.eq_or_lt with he|he
  · rw [← he,Real.zero_rpow hq.ne',zero_mul]
    positivity
  have h₂ := dissipation hu hb hγ hg hd ⟨he,hs.2⟩ (p := 8/ν₀)
    (fun r hr => hmax (Icc_subset_Icc_right hs.2 hr))
  have hf := hu.slice _ hs
  refine absorb hν ⟨he,hs.2.trans hT⟩ hr (Center.diss_nonneg b γ hf.density) hR h₂ ?_
  intro ρ hρ
  exact (UniformCrossing.information_le hf 0).trans
    ((UniformScore.weighted 0 hf hc ha (hl s hs) hγ hb hρ hk).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (hm s hs) (remainder_nonneg _ _ _))))

end FisherCreation
end FengWangKac.Boltzmann.Continuation.Partial
