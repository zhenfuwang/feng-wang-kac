import FengWangKac.BoltzmannHSLsPair

/-! # Absolute differences between collision increments on a rotating frame -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized

variable {W₀ : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


namespace Modulus

theorem radial_lift {P : Pair → ℝ} (hm : Measurable P) (hn : ∀ p, 0 ≤ P p)
    (hK : Expected volume (fun p => speed p ^ γ * P p) K) (s : ℝ) :
    Expected ((spinLaw γ).prod volume) (fun z => P (orbit s z)) K := by
  have hh (p : Pair) : 0 ≤ speed p ^ γ := Real.rpow_nonneg (speed_nonneg _) _
  have hk : 0 ≤ K := (integral_nonneg fun p => mul_nonneg (hh p) (hn p)).trans hK.le
  have hp := orbit_preserving γ s
  apply expected_extended (hm.comp hp.measurable) (fun _ => hn _) hk
  refine (hp.lintegral_comp hm.ennreal_ofReal).trans_le ?_
  rw [radialPairs,lintegral_withDensity_eq_lintegral_mul _ (radialPairs_meas γ) hm.ennreal_ofReal]
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (hh _)]
  exact extended_expected (fun p => mul_nonneg (hh p) (hn p)) hK

theorem orbit_distance (hγ : VerySoft γ) (hr : 0 < r) (hf : Density f) (hg : Density g)
    (h₁ : Expected volume (fun v => f v^3) B) (h₂ : Expected volume (fun v => g v^3) B) (s : ℝ) :
    Expected ((spinLaw γ).prod volume)
      (fun z => |orbitChange s f z - orbitChange s g z|) (4 * cost γ B r (velocityL1 f g)) := by
  have hmf : Measurable (product f f) :=
    (hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
  have hmg : Measurable (product g g) :=
    (hg.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  have hm := (hmf.sub hmg).abs
  have hi := radial_lift hm (fun _ => abs_nonneg _) (pair_change hγ hr hf hg h₁ h₂)
  have hp (r : ℝ) := (orbit_preserving γ r).measurable
  have hh := ((hi s).add (hi 0)).trans
    (show _ ≤ 4 * cost γ B r (velocityL1 f g) from le_of_eq (by ring))
  refine hh.mono ((((hmf.comp (hp s)).sub (hmf.comp (hp 0))).sub
    ((hmg.comp (hp s)).sub (hmg.comp (hp 0)))).abs) (fun _ => abs_nonneg _) (fun z => ?_)
  rw [orbitChange,orbitChange,sub_sub_sub_comm]
  exact abs_sub _ _

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
