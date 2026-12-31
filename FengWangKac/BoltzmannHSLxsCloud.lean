import FengWangKac.BoltzmannHSLxsLift

/-! # The projected law at each nonnegative time -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

def projected (B : Mixture b γ f I U) (hM : Budget U T M) (P : Fin k → Observable) :
    Cloud ((dynamics B).project P) Sample T (allowance I M) where
  μ t := (B.mix t).μ
  prob t := (B.mix t).prob
  Y t ω := sample P ((B.mix t).f ω)
  B t ω := push b γ P ((B.mix t).f ω)
  hm t _ := measurable_pi_lambda _ (fun i => scalar_measurable _ (P i).regular.meas)
  hb t _ := mixed_int (B.mix t) (dynamics B) P
  lift t ht := by
    have he : Expected volume (fun V => quartic V * U 1 (max 0 t) V) M := by
      rw [max_eq_right ht.1]
      exact hM t ht
    obtain ⟨c,hc,hh⟩ := lift_controls (B.mix t) he
    refine ⟨c,hc.integrable,hc.le,?_⟩
    filter_upwards [hh] with ω hω
    obtain ⟨a,ha,hh⟩ := hω
    rw [ha]
    exact ⟨a,rfl,rfl,hh⟩

theorem projected_bound (B : Mixture b γ f I U) (hM : Budget U T M) (P : Fin k → Observable) :
    ∃ R D, (projected B hM P).Bounded R D := by
  let D (i : Fin k) := Comparison.cost b (P i).K I
  have hd (i : Fin k) (_ : i ∈ Finset.univ) : 0 ≤ D i :=
    Comparison.cost_nonneg B.moment (P i).regular.nonneg _
  refine ⟨∑ i, (P i).M,∑ i, D i,fun t ht => .of_forall
    (fun ω => sample_bound P ((B.mix t).density ω)),fun t _ => ?_,
    Finset.sum_nonneg (fun i _ => (P i).nonneg),Finset.sum_nonneg hd⟩

  let g (ω : Sample) := push b γ P ((B.mix t).f ω)
  have hb (i : Fin k) : Expected (B.mix t).μ (fun ω => ‖g ω i‖) (D i) :=
    mixed_flow (P i).regular.toProbe (B.mix t) B.moment B.soft
  have hi (i : Fin k) (_ : i ∈ Finset.univ) := (hb i).integrable
  have hg : Integrable g (B.mix t).μ := mixed_int (B.mix t) (dynamics B) P
  calc
    (∫ ω, ‖g ω‖ ∂(B.mix t).μ) ≤ ∫ ω, ∑ i, ‖g ω i‖ ∂(B.mix t).μ := by
      refine integral_mono hg.norm (integrable_finset_sum _ hi) fun ω => ?_
      have hp (i : Fin k) (_ : i ∈ Finset.univ) := norm_nonneg (g ω i)
      exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg hp)).mpr
        (fun i => Finset.single_le_sum hp (Finset.mem_univ _))
    _ ≤ _ := by
      rw [integral_finset_sum _ hi]
      exact Finset.sum_le_sum fun i _ => (hb i).le

end Transport
end FengWangKac.Boltzmann
