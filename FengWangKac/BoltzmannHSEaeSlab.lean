import FengWangKac.BoltzmannHSEaeData

/-! # A slab estimate uniform in the normal and center -/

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

def slab (x : Velocity) (e : Direction) (r : ℝ) :=
  {v : Velocity | |⟪(e:Velocity),v-x⟫_ℝ| ≤ r}

theorem slab_meas (x : Velocity) (e : Direction) (r : ℝ) : MeasurableSet (slab x e r) :=
  measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

theorem slab_bound (hf : Density f) (ht : Relaxation.TranslationBound f K)
    (hr : 0 < r) (x : Velocity) (e : Direction) :
    (∫ v in slab x e r, f v) ≤ 3*r*K := by
  let A := {v : Velocity | ⟪(e:Velocity),v-x⟫_ℝ ≤ r}
  let z := (3*r) • (e:Velocity)
  have hz : ‖z‖ = 3*r := by simp [z,norm_smul,abs_of_pos hr]
  have hA : MeasurableSet A := measurableSet_le (Continuous.measurable (by fun_prop)) measurable_const

  let g := fun v => f (v-z)
  have hg : Integrable g := hf.integrable.comp_sub_right z
  have h₁ := hf.integrable.indicator hA
  have h₂ := hg.indicator hA
  rw [← integral_indicator (slab_meas x e r)]
  refine le_trans (integral_mono (hf.integrable.indicator (slab_meas x e r))
    (h₁.sub (h₂.comp_add_right z)) ?_) ?_
  · intro v
    change _ ≤ A.indicator f v - A.indicator g (v+z)
    have hv : ⟪(e:Velocity),(v+z)-x⟫_ℝ = ⟪(e:Velocity),v-x⟫_ℝ + 3*r := by
      rw [add_sub_right_comm,inner_add_right,show z = (3*r) • (e:Velocity) from rfl,real_inner_smul_right,
        real_inner_self_eq_norm_sq,unit_norm,one_pow,mul_one]
    simp only [indicator,A,slab,g,add_sub_cancel_right,mem_setOf,hv,abs_le]
    split_ifs <;> linarith [hf.nonneg v]
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ (h₂.comp_add_right _),integral_add_right_eq_self,
    integral_indicator hA,integral_indicator hA]
  refine (integral_change hf.integrable hg _).trans ?_
  rw [velocityL1_comm,← hz]
  exact ht z

theorem limit_slab (h : S.Limit φ u) (ht : 0 ≤ t) (hr : 0 < r)
    (x : Velocity) (e : Direction) :
    (∫ v in slab x e r, u t v) ≤ 3*r*(1+Fisher.information f) := by
  refine sub_nonpos.mp (ge_of_tendsto' (h.strong t ht) ?_)
  intro n
  rw [velocityL1_comm]
  exact (sub_le_sub_left (slab_bound (S.densities (φ n) ht) (S.translates _ ht) hr x e) _).trans
    (integral_change (h.density _ ht).integrable (S.positive _ ht).integrable _)

structure Regular (f : Velocity → ℝ) (ν₀ X B P : ℝ) : Prop extends Slice f ν₀ X B P where
  flat : ∀ x e, ∀ r > (0:ℝ), (∫ v in slab x e r, f v) ≤ B*r

theorem regular_data (h : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hX : 1 ≤ X) :
    ∃ B ≥ (1:ℝ), ∃ P : ℝ → ℝ, (∀ t, 1 ≤ P t) ∧
      (∀ T, IntegrableOn P (Ioc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioi 0), Regular (u t) ν₀ X B (P t) := by
  obtain ⟨B,hB,P,hP,hi,he⟩ := spatial_data h hb hu hX
  let B' := max B (3*(1+Fisher.information f))
  have hh : B ≤ B' := le_max_left _ _
  refine ⟨B',hB.trans hh,P,hP,hi,?_⟩
  filter_upwards [he,ae_restrict_mem measurableSet_Ioi] with t hf ht
  refine ⟨⟨hf.positive,hf.below,hf.high,hf.factor.trans hh,hf.time,hf.basic,
    hf.weight.trans hh,fun x r hr => (hf.ball x r hr).trans
      (mul_le_mul_of_nonneg_right hh (sq_nonneg _)),hf.riesz⟩,fun x e r hr => ?_⟩
  exact (limit_slab h (mem_Ioi.mp ht).le hr x e).trans
    (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right (le_max_right _ _) hr.le))

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
