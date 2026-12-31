import FengWangKac.BoltzmannHSEbxPrice

/-! # Uniform spatial translation control at the physical limit -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
theorem translation_change (hf : Density f) (hg : Density g)
    (ht : Relaxation.TranslationBound f M) (z : Velocity) :
    (∫ v, |g (v-z)-g v|) ≤ velocityL1 f g + (‖z‖*M + velocityL1 f g) := by
  have hi : Integrable (fun v => |f v-g v|) := (hf.integrable.sub hg.integrable).abs
  have hj : Integrable (fun v => |f (v-z)-f v|) :=
    ((hf.integrable.comp_sub_right z).sub hf.integrable).abs
  have hh : Integrable (fun v => |g (v-z)-g v|) :=
    ((hg.integrable.comp_sub_right z).sub hg.integrable).abs
  refine (integral_mono hh ((hi.comp_sub_right z).add (hj.add hi)) fun v => ?_).trans ?_
  · refine (abs_sub_le _ (f (v-z)) _).trans ?_
    rw [abs_sub_comm (g (v-z))]
    exact add_le_add le_rfl (abs_sub_le _ _ _)
  refine (integral_add (hi.comp_sub_right z) (hj.add hi)).trans_le ?_
  simp only [Pi.add_apply]
  rw [integral_add hj hi]
  have he := integral_sub_right_eq_self (μ := volume) (fun v => |f v-g v|) z
  rw [he]
  exact add_le_add le_rfl (add_le_add (ht z) le_rfl)

theorem translation_limit (hl : S.Limit φ u) (ha : 0 ≤ a) :
    Relaxation.TranslationBound (u a) (1+Fisher.information f) := by
  intro z
  have hh := (hl.strong a ha).add
    (tendsto_const_nhds (x := ‖z‖*(1+Fisher.information f)) |>.add (hl.strong a ha))
  rw [zero_add,add_zero] at hh
  exact ge_of_tendsto' hh fun n =>
    translation_change (S.densities (φ n) ha) (hl.density _ ha) (S.translates _ ha) z

theorem control_of_parabolic (hp : Parabolic u X δ C t τ)
    (hM : C ≤ M) (h₀ : 0 ≤ M) (ha : a ∈ Icc t τ) :
    Controlled (value (u a)) X M δ := by
  refine ⟨fun x hx => ⟨(hp.1 _ ha _ hx).1,(hp.1 _ ha _ hx).2.trans hM⟩,?_⟩
  intro x hx y hy
  rcases eq_or_ne x y with he|he
  · subst y
    rw [sub_self,abs_zero]
    positivity
  have hr := norm_sub_pos_iff.mpr he
  exact (hp.2 a ha a ha x hx y hy _ hr le_rfl (by rw [sub_self,abs_zero]; positivity)).trans
    (mul_le_mul_of_nonneg_right hM (by positivity))

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
