import FengWangKac.BoltzmannTailRegularityLate
import FengWangKac.BoltzmannSpatialPointInterval

/-! # Common profiles on an unbounded time interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace TailRegularity
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open Spatial Comparison EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {k : ℕ} {j κ c₀ : ℝ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}
open Partial Partial.Smoothing

def BoundedFrom (u : ℝ → Velocity → ℝ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∃ M > (0:ℝ), ∀ t ≥ s, ∀ᵐ v, u t v ≤ M

def AvailableFrom (u : ℝ → Velocity → ℝ) (s δ : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ M, ∀ T, Slab u s T c M δ

def RegularFrom (u : ℝ → Velocity → ℝ) (s δ : ℝ) : Prop :=
  ∃ M, ∀ t ≥ s, Bound (LocalMass.value (u t)) M δ

theorem begin_slab (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : BoundedFrom u s) : AvailableFrom u s 0 := by
  obtain ⟨ha,M,hM,hh⟩ := hs
  obtain ⟨c,A,hF⟩ := CompactChaos.uniform_floor S φ hb
  have hc := (hF 0 le_rfl).amplitude
  have hA := (hF 0 le_rfl).exponent
  let L := max M c
  have hm : M ≤ L := le_max_left _ _
  have hL := hM.trans_le hm
  refine ⟨min L (c*exp (-A*10^2)),by positivity,budget f L,fun T t ht => ?_⟩
  have ht' := ha.trans ht.1
  let g := Partial.Smoothing.version S φ t
  let G := fun x => min L (g x)
  have hg : Density g := (Partial.Smoothing.version_limit hl).density _ ht'
  have he : G =ᵐ[volume] u t := by
    filter_upwards [Partial.Smoothing.version_eq hl ht',hh t ht.1] with v hv hv'
    exact ((min_eq_right ((show g v ≤ M from hv.trans_le hv').trans hm))).trans hv
  have hn (x) : G x ∈ Icc (0:ℝ) L :=
    ⟨le_min hL.le (hg.nonneg _),min_le_left _ _⟩
  have hd : Bound G L 0 := by
    refine ⟨hn,fun x y => ?_⟩
    rw [Real.rpow_zero,mul_one]
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hn y).1).trans (hn x).2,
      (sub_le_self _ (hn x).1).trans (hn y).2⟩
  refine ⟨G,he.symm,make_profile hl ht' (measurable_const.min hg.measurable) he hd
    ⟨le_rfl,zero_lt_one⟩,fun w hw => min_le_min le_rfl ?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ (norm_nonneg w) hw 2)
      (neg_nonpos.mpr hA.le))) hc.le) ((hF t ht').lower w)

theorem RegularFrom.available (h : RegularFrom u s δ) (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : 0 ≤ s) (hd : δ ∈ Ioo (0:ℝ) 1) : AvailableFrom u s δ := by
  obtain ⟨M,hm⟩ := h
  obtain ⟨c,hc,hh⟩ := continuous_floor hl hb
  refine ⟨c,hc,budget f M,fun T t ht => ?_⟩
  have hu := hs.trans ht.1
  specialize hm t ht.1
  have hg := value_ae (hl.density t hu)
  have he := hm.cont hd.1
  exact ⟨_,hg.symm,make_profile hl hu he.measurable hg hm ⟨hd.1.le,hd.2⟩,
    hh t hu _ he hg⟩

theorem RegularFrom.lower (h : RegularFrom u s δ) (he : α ∈ Icc (0:ℝ) δ) : RegularFrom u s α := by
  obtain ⟨M,hm⟩ := h
  exact ⟨M,fun t ht => (hm t ht).lower he⟩

end TailRegularity
end FengWangKac.Boltzmann.Continuation.Viscosity
