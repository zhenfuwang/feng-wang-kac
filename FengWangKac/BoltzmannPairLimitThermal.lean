import FengWangKac.BoltzmannPairLimitMarginal
import FengWangKac.BoltzmannHSUvGluing

/-! # Thermal references and the limiting entropy change -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem cold (hf : Floor f c A) :
    ∃ τ > 0, ∃ m : ℝ, ∀ v, m ≤ log (f v/thermal τ 0 v) := by
  let τ := 1/(2*A)
  have ha := hf.exponent
  have ht : 0 < τ := by unfold τ; positivity
  have hh : 1/(2*τ) = A := by unfold τ; field_simp
  refine ⟨τ,ht,log (c/thermalScale τ),fun v =>
    log_le_log (div_pos hf.amplitude (thermalScale_pos ht)) ?_⟩
  rw [thermal,sub_zero,hh,le_div_iff₀ ((thermal_density ht 0).pos v |>.trans_eq (by
    rw [thermal,sub_zero,hh]))]
  rw [bell,← mul_assoc,div_mul_cancel₀ _ (thermalScale_pos ht).ne']
  exact hf.lower v

theorem thermal_change (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (ht : 0 ≤ t) (hτ : 0 < τ) :
    velocityEntropy (u 0) (thermal τ 0) - velocityEntropy (u t) (thermal τ 0) =
      boltzmannEntropy (u 0) - boltzmannEntropy (u t) := by
  obtain ⟨_,hK⟩ := Viscosity.thermal_test hτ 0
  have he (s) (hs : 0 ≤ s) := (Viscosity.relative_eq (hP.density s hs) (thermal_density hτ 0)
    (hP.boltzmann hs).1 (hP.quadratic hs hK).1).2
  have hh : (∫ v, log (thermal τ 0 v)*u t v) = (∫ v, log (thermal τ 0 v)*f v) := by
    refine tendsto_nhds_unique (hP.quadratic ht hK).2
      (tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_))
    obtain ⟨_,_,_,_,_,hq⟩ := P.slice (φ n) ht
    have h := P.conserved (φ n) ht
    dsimp only
    rw [log_thermal_mean hτ 0 hf.density hf.bounds,log_thermal_mean hτ 0 hq.density hq.bounds,
      h.mass,h.energy,h.momentum]
  rw [he 0 le_rfl,he t ht,hh,hP.initial]
  ring

theorem initial_point (hP : P.Limit φ u) (hf : LogSlice f c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ) : CompactChaos.Point (particles hf hb hγ) u 0 := by
  unfold CompactChaos.Point entropyAt
  rw [hP.initial]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [particles,dif_pos hn,normalizedEntropy]
  have he : entropyDensity (hf.datum.solution hn hb hγ.nonpos 0) (tensorDensity f) =ᵐ[volume]
      (fun _ => 0) := by
    filter_upwards [hf.datum.solution_zero hn hb hγ.nonpos] with V hv
    simp [entropyDensity,hv,div_self (tensorDensity_pos hf.density.pos V).ne']
  rw [integral_congr_ae he,integral_zero,mul_zero]

end Continuation.PairLimit
end FengWangKac.Boltzmann
