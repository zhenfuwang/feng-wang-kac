import FengWangKac.BoltzmannSpatialOscillation

/-! # Bounded representatives and the zeroth step of the iteration -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace Spatial
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Appendix.ClassicalUpgrade hiding sample
open EndpointStrip
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}
variable {j k : ℕ} {H N Z G E P Q p q θ ξ α₀ β₀ δ₀ : ℝ}
variable {h y z x₁ v₁ w₁ : Velocity} {J J' : Spin} {ψ χ : Velocity → ℝ}
variable {F : Spin × Velocity → ℝ} {U : Velocity → ℝ} {A₀ : Spin → ℝ}
variable {e e' σ : Direction} {L₀ V W : Frame} {H₀ : Velocity → ℝ}

def Bound (g : Velocity → ℝ) (M δ : ℝ) : Prop :=
  (∀ x, g x ∈ Icc (0:ℝ) M) ∧ ∀ x y, |g x-g y| ≤ M*‖x-y‖^δ

def budget (f : Velocity → ℝ) (M : ℝ) := max (max 1 M) (1+Fisher.information f)

theorem budget_one (f : Velocity → ℝ) (M : ℝ) : 1 ≤ budget f M :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem make_profile (hl : S.Limit φ u) (ht : 0 ≤ t)
    (hm : Measurable g) (he : g =ᵐ[volume] u t) (h : Bound g M δ)
    (hd : δ ∈ Ico (0:ℝ) 1) : Profile g (budget f M) δ := by
  have hu := hl.density t ht
  have hg : Density g := ⟨hm,fun x => (h.1 x).1,hu.integrable.congr he.symm,
    (integral_congr_ae he).trans hu.mass⟩
  have hv : velocityL1 (u t) g = 0 :=
    integral_eq_zero_of_ae (he.mono fun _ hw => by simp [hw])
  have h₁ : M ≤ budget f M := (le_max_right _ _).trans (le_max_left _ _)
  have h₂ : 1+Fisher.information f ≤ budget f M := le_max_right _ _
  refine ⟨hg,budget_one _ _,hd,fun v => (h.1 v).2.trans h₁,fun v w =>
    (h.2 v w).trans (mul_le_mul_of_nonneg_right h₁ (by positivity)),fun z => ?_,fun v s hs => ?_⟩
  · have hh := translation_change hu hg (translation_limit hl ht) z
    rw [hv,zero_add,add_zero] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))
  exact (Raw.limit_turn hl ht hg he v s hs).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₂ (by norm_num)) hs.1.le)

def Available (u : ℝ → Velocity → ℝ) (s t δ : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ M, Slab u s t c M δ

theorem initial (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : EndpointStrip.Strip u s T) : Available u s T 0 := by
  obtain ⟨ha,M,hM,hh⟩ := hs
  obtain ⟨c,A,hF⟩ := CompactChaos.uniform_floor S φ hb
  have hc := (hF 0 le_rfl).amplitude
  have hA := (hF 0 le_rfl).exponent
  let L := max M c
  have hm : M ≤ L := le_max_left _ _
  have hL := hM.trans_le hm
  refine ⟨min L (c*exp (-A*10^2)),by positivity,budget f L,fun t ht => ?_⟩
  have ht' := ha.trans ht.1
  let g := Partial.Smoothing.version S φ t
  let G := fun x => min L (g x)
  have hg : Density g := (Partial.Smoothing.version_limit hl).density _ ht'
  have he : G =ᵐ[volume] u t := by
    filter_upwards [Partial.Smoothing.version_eq hl ht',hh t ht] with v hv hv'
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

end Spatial
end FengWangKac.Boltzmann.Continuation.Viscosity
