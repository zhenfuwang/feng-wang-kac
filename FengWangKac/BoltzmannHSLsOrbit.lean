import FengWangKac.BoltzmannHSLsMixed

/-! # The fixed-angle collision increment is time-Lipschitz before angular integration -/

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

variable {S : Scheme b γ f} (h : S.Limit φ u)

include h in
theorem pair_lipschitz (hs : 0 ≤ s) (ht : s ≤ t) :
    Expected volume (fun p => speed p ^ γ * |product (u t) (u t) p - product (u s) (u s) p|)
      (2 * (pairPrice b γ f * |t-s|)) := by
  have hf := h.density t (hs.trans ht)
  have hg := h.density s hs
  have hi := mixed_lipschitz h hs ht hf (h.cubic (hs.trans ht))
  have hj := Fisher.Temporal.reverse (mixed_lipschitz h hs ht hg (h.cubic hs))
  have hp : Measurable (product (u t) (u t)) :=
    (hf.measurable.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
  have hq : Measurable (product (u s) (u s)) :=
    (hg.measurable.comp measurable_fst).mul (hg.measurable.comp measurable_snd)
  rw [two_mul]
  refine (hi.add hj).mono ((continuous_speed.measurable.pow_const _).mul ((hp.sub hq).abs))
    (fun p => mul_nonneg (Real.rpow_nonneg (speed_nonneg _) _) (abs_nonneg _)) (fun p => ?_)
  rw [speed_swap,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (speed_nonneg _) _)
  have he : product (u t) (u t) p - product (u s) (u s) p =
      (u t p.1-u s p.1) * u t p.2 + (u t p.2-u s p.2) * u s p.1 := by unfold product;ring
  rw [he]
  exact (abs_add_le _ _).trans_eq (by
    rw [abs_mul,abs_mul,abs_of_nonneg (hf.nonneg _),abs_of_nonneg (hg.nonneg _)];rfl)

include h in
theorem orbital_lipschitz (hs : 0 ≤ s) (ht : s ≤ t) (θ : ℝ) :
    StrongLimit.total γ θ (u t) (u s) ≤ 4 * pairPrice b γ f * |t-s| := by
  have h₁ := (h.density t (hs.trans ht)).measurable
  have h₂ := (h.density s hs).measurable
  have hmf : Measurable (product (u t) (u t)) :=
    (h₁.comp measurable_fst).mul (h₁.comp measurable_snd)
  have hmg : Measurable (product (u s) (u s)) :=
    (h₂.comp measurable_fst).mul (h₂.comp measurable_snd)
  have hm := (hmf.sub hmg).abs
  have hi := radial_lift hm (fun _ => abs_nonneg _) (pair_lipschitz h hs ht)
  have hh := (hi θ).add (hi 0)
  have hj := orbit_distance S.soft one_pos (h.density t (hs.trans ht)) (h.density s hs)
    (h.cubic (hs.trans ht)) (h.cubic hs) θ
  refine (integral_mono hj.integrable hh.integrable ?_).trans (hh.le.trans_eq (by ring))
  intro z
  change |orbitChange θ (u t) z - orbitChange θ (u s) z| ≤ _
  rw [orbitChange,orbitChange,sub_sub_sub_comm]
  exact abs_sub _ _

def timePrice (b : Angular) (γ : ℝ) (f : Velocity → ℝ) := max
  (4 * Fisher.Temporal.cost γ (Fisher.cubicCap f) (Fisher.information f))
  (4 * pairPrice b γ f)

include h in
theorem gap_time (hs : 0 ≤ s) (ht : s < t) :
    StrongLimit.gap b γ (u t) (u s) ≤
      timePrice b γ f * Appendix.ClassicalUpgrade.modulus b |t-s| := by
  have he := hs.trans ht.le
  apply gap_angular h he hs (abs_pos.mpr (sub_pos.mpr ht).ne')
  intro θ hθ
  rcases le_total θ |t-s| with hh|hh
  · rw [min_eq_left hh]
    have ha := StrongLimit.total_bound h he hs θ
    rw [abs_of_nonneg hθ,Real.norm_of_nonneg (StrongLimit.total_nn _ _ _ _)] at ha
    exact ha.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hθ)
  rw [min_eq_right hh]
  exact (orbital_lipschitz h hs ht.le θ).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end Modulus

end Continuation.Viscosity
end FengWangKac.Boltzmann
