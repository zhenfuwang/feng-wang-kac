import FengWangKac.BoltzmannHSLrFatou

/-! # Absolute collision variation, including cubic dual tests -/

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


open Appendix.ClassicalUpgrade (FirstMoment moment)

theorem sample_expected (hb : FirstMoment b) (γ : ℝ)
    (hm : Measurable F) (hn : ∀ x, 0 ≤ F x)
    (h : ∀ s, FoldAngle s → Expected ((spinLaw γ).prod volume)
      (fun z => F (eventAt z.2 s z.1)) (K*s)) :
    Expected (full b γ).law F (K * moment b) := by
  have hk : 0 ≤ K := by
    have hp : FoldAngle (π/2) := ⟨by positivity,le_rfl⟩
    have hh := (integral_nonneg (μ := (spinLaw γ).prod volume)
      (fun z => hn (eventAt z.2 (π/2) z.1))).trans (h _ hp).le
    exact nonneg_of_mul_nonneg_left hh (by positivity)
  refine expected_extended hm hn (mul_nonneg hk hb.nonneg) ?_
  have hq : 0 ≤ᵐ[angleMeasure b] fun s => K*s :=
    (angleMeasure_range hb.folded).mono fun _ hs => mul_nonneg hk hs.1.le
  rw [law_spin _ _ hm.ennreal_ofReal,moment,← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal (hb.first.const_mul _) hq]
  apply lintegral_mono_ae
  filter_upwards [angleMeasure_range hb.folded] with s hs
  exact extended_expected (fun _ => hn _) (h s hs)

theorem orbit_expected (hb : FirstMoment b) (γ : ℝ) (hm : Measurable f)
    (hg : Measurable g) (hn : ∀ v, 0 ≤ g v)
    (h : ∀ s, FoldAngle s → Expected ((spinLaw γ).prod volume)
      (fun z => |orbitChange s f z| * g z.2) (K*|s|)) :
    Expected (full b γ).law (fun x => |difference f x| * g (before x).1) (K*moment b) := by
  refine sample_expected hb γ ((difference_meas hm).abs.mul (hg.comp measurable_fst.fst))
    (fun x => mul_nonneg (abs_nonneg _) (hn _)) (fun s hs => ?_)
  have hh := h s hs
  rw [abs_of_pos hs.1] at hh
  have he : (fun z : Spin × Velocity => |orbitChange s f z| * g z.2)
      =ᵐ[(spinLaw γ).prod volume] (fun z => |difference f (eventAt z.2 s z.1)| * g z.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (spinLaw_pos γ)] with z hz
    rw [orbitChange_eq,difference_eq _ _ _ hz]
  exact ⟨hh.integrable.congr he,(integral_congr_ae he.symm).trans_le hh.le⟩

namespace Scheme.Limit
variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem dual (ht : 0 ≤ t) (hg : Fisher.Temporal.Dual.Admissible g) :
    Expected (full b γ).law (fun x => |difference (u t) x| * g (before x).1) (dualPrice b γ f) :=
  orbit_expected S.base γ (h.density t ht).measurable hg.meas hg.nn
    (fun _ hs => h.orbit_dual ht hg (by rw [abs_of_pos hs.1];exact hs.2))

theorem flux_bound (ht : 0 ≤ t) :
    Expected (full b γ).law (fun x => |difference (u t) x|) (fluxPrice b γ f) := by
  have hh := orbit_expected S.base γ (h.density t ht).measurable
    (measurable_const (a := (1:ℝ))) (fun _ => zero_le_one)
    (K := 2 * Fisher.Temporal.cost γ (Fisher.cubicCap f) (Fisher.information f))
    (fun s _ => by simpa only [mul_one] using h.orbit_variation ht s)
  simpa only [mul_one,fluxPrice] using hh

theorem difference_integrable (ht : 0 ≤ t) :
    Integrable (difference (u t)) (full b γ).law :=
  (h.flux_bound ht).integrable.mono' (difference_meas
    (h.density t ht).measurable).aestronglyMeasurable (ae_of_all _ fun _ => (Real.norm_eq_abs _).le)

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
