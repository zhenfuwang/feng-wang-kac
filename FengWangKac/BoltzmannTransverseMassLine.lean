import FengWangKac.BoltzmannTransverseMassTube

/-! # Integration along a line and the dimension of tube masses -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}

def tubeCost (D B j : ℝ) := 4*D*B*2^j

theorem Distribution.tube_pos (h : Distribution g x D B j ρ) : 0 < tubeCost D B j := by
  have hD := h.range
  have hB := h.bound
  unfold tubeCost
  positivity

theorem Distribution.tube_bound (h : Distribution g x D B j ρ)
    (hr : r ∈ Ioc (0:ℝ) 1) (hρ : ρ ≤ r) (e : Direction) :
    (∫ w in tube x e r, g w) ≤ tubeCost D B j * r^(j-1) := by
  let I := Icc (-2*D) (2*D)
  have hi := h.line_integrable e r
  have hr' := hr.1
  have hD := h.range
  have hpoint (w) : (tube x e r).indicator (fun w => r*g w) w ≤
      ∫ t in I, sampleLine x e r g t w := by
    have hp : ∀ t, 0 ≤ sampleLine x e r g t w :=
      fun t => indicator_nonneg (fun _ _ => h.nonneg _) _
    by_cases hw : w ∈ tube x e r
    · rw [indicator_of_mem hw]
      rcases (h.nonneg w).eq_or_lt with hg|hg
      · rw [← hg,mul_zero]; exact integral_nonneg hp
      obtain ⟨s,hs,hh⟩ := segment h.range hr (h.support _ hg) hw
      have hm : Measurable (fun t => sampleLine x e r g t w) := by
        simp only [sampleLine,indicator,mem_closedBall]
        exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
          measurable_const measurable_const
      have hk : IntegrableOn (fun t => sampleLine x e r g t w) I :=
        (integrableOn_const (C := g w) measure_Icc_lt_top.ne).mono' hm.aestronglyMeasurable
          (ae_of_all _ fun t => (Real.norm_of_nonneg (hp t)).trans_le
            (indicator_le_self' (fun _ _ => h.nonneg _) _))
      refine le_trans (le_of_eq ?_) (setIntegral_mono_set hk (ae_of_all _ hp) (Eventually.of_forall hs))
      change r*g w = ∫ t in Icc s (s+r), sampleLine x e r g t w
      rw [setIntegral_congr_fun measurableSet_Icc (f := fun t => sampleLine x e r g t w)
        (g := fun _ => g w)
        (fun t ht => indicator_of_mem (hh _ ht) _),
        setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith),add_sub_cancel_left]
    rw [indicator_of_notMem hw]
    exact integral_nonneg hp
  have hi' := (h.mass.integrable.const_mul r).indicator (tube_meas x e r)
  have he := integral_mono hi' hi.integral_prod_right hpoint
  simp only [Function.uncurry_apply_pair] at he
  rw [integral_indicator (tube_meas x e r),integral_const_mul,← integral_integral_swap hi] at he
  have h₁ : r * (∫ w in tube x e r, g w) ≤ ∫ _ in I, B*(2*r)^j := by
    refine he.trans (integral_mono hi.integral_prod_left
      (integrableOn_const measure_Icc_lt_top.ne) fun t => ?_)
    change (∫ w, (closedBall _ (2*r)).indicator g w) ≤ _
    rw [integral_indicator measurableSet_closedBall]
    exact h.balls _ (by positivity) (by linarith) _
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith)] at h₁
  apply le_of_mul_le_mul_left _ hr'
  refine h₁.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr'.le,Real.rpow_sub hr',Real.rpow_one,tubeCost]
  field_simp
  ring

end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
