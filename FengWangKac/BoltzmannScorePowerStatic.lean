import FengWangKac.BoltzmannScorePowerOriented

/-! # Absorption and weighted score coercivity at exponent two plus nu -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ScorePower
open Appendix.ClassicalUpgrade hiding sample
open Fisher Fisher.LocalCap Appendix.Regularized Appendix.Regularized.Transport
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x y z ξ ζ h : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i j k : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y H N Z G E Q p q θ c₀ A₀ R₀ L₀ : ℝ}
variable {J J' : Spin} {V W : Frame} {e e' σ : Direction}
variable {F : Spin → ℝ} {ψ : ℝ → ℝ} {P₀ : ℝ → Spin → ℝ}
open LocalMass.Interior.Bootstrap.Flow

def budget (k : ℕ) (ν₀ T l m : ℝ) (b : Angular) (γ : ℝ) (f : Velocity → ℝ) :=
  dissFactor k ν₀ T l m * PowerWeight.Retained.diss (k+5) b γ f +
  dataFactor m T (Fisher.information f) *
    (Relaxation.moment (2*((k+5)+1)) f + PowerWeight.info (k+5) f)

theorem integrated_oriented (hf : LogSlice f c C a A L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hu : ν₀ ≤ 1) (hm : 0 < m) (hl : Floor f m)
    (hT : 0 < T) (k : ℕ) :
    (π*4/3) * (∫ x, target k ν₀ f x) ≤ budget k ν₀ T l m b γ f +
      8 * rebate k T * (size * ∫ x, target k ν₀ f x) := by
  obtain ⟨hi,he,hj⟩ := decomposition (k+5) hf hb.folded hγ
  have hh : Expected volume (hour (k+5) b γ f) (PowerWeight.Retained.diss (k+5) b γ f) :=
    ⟨hi,he.le⟩
  have ht : Expected volume (target k ν₀ f) (∫ x, target k ν₀ f x) :=
    ⟨target_int hf hb.exponent.1.le hu k,le_rfl⟩
  obtain ⟨ha,hg⟩ := aggregate_total hf hT ht
  have h₁ := hh.scale (dissFactor_pos k ν₀ hT hb.lower_pos hm).le
  have h₂ := (data_bound hf k).scale
    (dataFactor_pos hm hT (Weighted.information_nonnegative f)).le
  have h₃ := ha.scale (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (rebate_pos k T).le)
  have hq := (h₁.add h₂).add h₃
  rw [← integral_const_mul]
  refine le_trans (integral_mono_ae (ht.integrable.const_mul _) hq.integrable ?_) hq.le
  filter_upwards [hj,hg] with x hx hy
  exact oriented hf hb hγ hu hm hl hT hx hy

/-- The scale is independent of the Gaussian comparison constants, the density,
the angular and kinetic exponents, and the lower bound on the partner ball. -/
theorem static (k : ℕ) : ∃ T > (0:ℝ), ∀ {f : Velocity → ℝ} {b : Angular} {β : ℝ → ℝ}
    {c C a A L γ ν₀ l D m : ℝ}, LogSlice f c C a A L → PowerAngles b β ν₀ (π/2) l D →
    VerySoft γ → ν₀ ≤ 1 → 0 < m → Floor f m →
    Expected volume (target k ν₀ f) (budget k ν₀ T l m b γ f / ((π*4/3)/2)) := by
  obtain ⟨T,hT,hs⟩ := choose_scale k
  refine ⟨T,hT,?_⟩
  intro f b β c C a A L γ ν₀ l D m hf hb hγ hu hm hl
  refine ⟨target_int hf hb.exponent.1.le hu k,?_⟩
  rw [le_div_iff₀ (by positivity)]
  have hi := integrated_oriented hf hb hγ hu hm hl hT k
  have hn : 0 ≤ ∫ x, target k ν₀ f x := integral_nonneg (target_nn hf.density k ν₀)
  linarith only [hi,mul_le_mul_of_nonneg_right hs hn]

end ScorePower
end FengWangKac.Boltzmann.Continuation.Viscosity
