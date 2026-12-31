import FengWangKac.BoltzmannHSLnThermal

/-! # Entropy monotonicity and Pinsker inequalities for limiting curves -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



theorem entropy_nonneg (hf : Density f) (hg : PositiveDensity g)
    (hi : Integrable (fun v => f v * log (f v / g v))) : 0 ≤ velocityEntropy f g := by
  have hh : 0 = ∫ v, f v - g v := by
    rw [integral_sub hf.integrable hg.integrable,hf.mass,hg.mass,sub_self]
  rw [hh]
  refine integral_mono (hf.integrable.sub' hg.integrable) hi ?_
  intro v
  dsimp only
  rcases (hf.nonneg v).eq_or_lt with h|h
  · simp only [← h,zero_mul,zero_sub]
    exact neg_nonpos.mpr (hg.pos v).le
  have he := Real.log_le_sub_one_of_pos (div_pos (hg.pos v) h)
  rw [log_div (hg.pos v).ne' h.ne'] at he
  rw [log_div h.ne' (hg.pos v).ne']
  linarith only [(le_div_iff₀ h).mp (le_sub_iff_add_le.mp he)]

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem monotone (hT : 0 < T) (w : Velocity) :
    AntitoneOn (fun t => velocityEntropy (u t) (thermal T w)) (Ici 0) := by
  intro s hs t ht hst
  refine le_of_tendsto_of_tendsto (h.relative ht hT w).2 (h.relative hs hT w).2
    (Eventually.of_forall (fun n => ?_))
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular (φ n) t ht
  exact Damping.entropy_antitone hu (S.first_law _).folded (S.kinetic _) hT w ⟨hs,hst⟩
    (right_mem_Icc.mpr ht) hst

theorem nonnegative (ht : 0 ≤ t) (hT : 0 < T) (w : Velocity) :
    0 ≤ velocityEntropy (u t) (thermal T w) :=
  entropy_nonneg (h.density t ht) (thermal_density hT w) (h.relative ht hT w).1

theorem pinsker (ht : 0 ≤ t) (hT : 0 < T) (w : Velocity) :
    velocityL1 (u t) (thermal T w) ≤ √(2*velocityEntropy (u t) (thermal T w)) := by
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hT w
  have hh := (embed_tendsto (seq := fun n => S.path (φ n) t)
    (fun n => (S.densities (φ n) ht).integrable) (h.density t ht).integrable).mpr (h.strong t ht)
  rw [← dist_embed (h.density _ ht).integrable hg.density.integrable]
  refine le_of_tendsto_of_tendsto (hh.dist (tendsto_const_nhds (x := embed (thermal T w))))
    (((h.relative ht hT w).2.const_mul 2).sqrt) (Eventually.of_forall fun n => ?_)
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice (φ n) ht
  dsimp only
  rw [dist_embed hs.density.integrable hg.density.integrable]
  exact LongTime.pinsker hs hg

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
