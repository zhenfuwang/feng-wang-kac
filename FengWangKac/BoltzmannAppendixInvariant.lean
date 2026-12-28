import FengWangKac.BoltzmannAppendixTestMoment
import FengWangKac.BoltzmannLocalMoments

/-! # Conservation of physical mass, momentum and kinetic energy on every joined interval -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

theorem Segment.invariant (h : Segment (angleMeasure b) γ a u T K L R)
    (hb : b.Cutoff) (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) (ht : t ∈ Icc (0:ℝ) T)
    (hc : CollisionInvariant ψ) (hm : Measurable ψ)
    (hi : Integrable (fun v => ψ v * thermal a 0 v)) :
    (∫ v, ψ v * dressed a (u t) v) = ∫ v, ψ v * dressed a (u 0) v := by
  letI := hb.angleFinite
  let P := fun v => ψ v * thermal a 0 v
  have hm' : Measurable P := hm.mul hp.base.smooth.continuous.measurable
  have hi' : Integrable (fun v => P v * tail 8 v) :=
    hi.norm.mono' (hm'.mul (tail_continuous _).measurable).aestronglyMeasurable
      (ae_of_all _ fun v => by
        rw [norm_mul,Real.norm_of_nonneg (tail_pos 8 v).le]
        exact mul_le_of_le_one_right (norm_nonneg (P v)) (tail_one 8 v))
  let F := fun s => ∫ v, P v * u s v
  have hd (r : ℝ) (hr : r ∈ Ioo (0:ℝ) T) : HasDerivAt F 0 r := by
    have h₀ := (hc.regular hb hγ hp (h.guard r (Ioo_subset_Icc_self hr)).cap.sup hm hi).2
    rw [← h₀]
    exact h.moment_derivative hγ hp hm' hi' hr
  simp only [dressed,← mul_assoc]
  change F t = F 0
  rcases ht.1.eq_or_lt with hz|he
  · rw [← hz]
  obtain ⟨r,_,hr⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0:ℝ)) he
    ((h.moment_continuous hm' hi').mono (Icc_subset_Icc le_rfl ht.2))
    (fun r hr => hd r ⟨hr.1,hr.2.trans_le ht.2⟩)
  rw [sub_zero] at hr
  exact sub_eq_zero.mp (by simpa only [zero_mul] using (div_eq_iff he.ne').mp hr.symm)

theorem Segment.moments (h : Segment (angleMeasure b) γ a u T K L R)
    (hb : b.Cutoff) (hγ : VerySoft γ) (hp : MaxwellBounds a Λ) (ht : t ∈ Icc (0:ℝ) T) :
    SameMoments (dressed a (u t)) (dressed a (u 0)) := by
  have ha := hp.base.temperature
  have hd := thermal_density ha 0
  have he : HasEnergy (thermalLaw ha) := (thermal_proxy ha).integrable_energy
  constructor
  · have hi : Integrable (fun v => (1:ℝ)*thermal a 0 v) := hd.integrable.const_mul _
    simpa only [one_mul] using h.invariant hb hγ hp ht (ψ := fun _ => 1)
      (fun _ _ => rfl) measurable_const hi
  · intro ξ
    refine h.invariant hb hγ hp ht (ψ := fun v => ⟪v,ξ⟫_ℝ) ?_ (by fun_prop)
      ((velocityLaw_integrable hd).mp (he.first.inner_const (𝕜 := ℝ) ξ))
    intro p σ
    rw [← inner_add_left,← inner_add_left,momentum]
  exact h.invariant hb hγ hp ht (ψ := fun v => ‖v‖^2) energy_outgoing (by fun_prop)
    ((velocityLaw_integrable hd).mp he)

end Regularized
end Appendix

end FengWangKac.Boltzmann
