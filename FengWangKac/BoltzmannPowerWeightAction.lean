import FengWangKac.BoltzmannPowerWeightEnergy

/-! # First variations of cutoff collisions with polynomial weights -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Fisher
open JointEntropyPair Sharp Sums InformationTheory LongTime
open Appendix Appendix.Regularized Appendix.Regularized.Transport
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {ξ η z y p₁ p₂ q₁ q₂ : Velocity} {e d₀ e' : Direction} {r' Λ U J₀ B₀ K₀ D₀ : ℝ}
variable {x₀ x₁ x₂ : Event} {m₀ : ℕ} {h : Velocity → ℝ}
variable {P P' : Event → ℝ} {q₀ : Pair} {S₀ : Shell} {F₀ : Frame} {x₃ : Spin}
variable {G₀ G₁ G₂ : Velocity →L[ℝ] ℝ} {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {φ φ₀ : Velocity → Velocity} {s₀ d₁ d₂ : ℝ} {i₀ : Fin 3}
variable {rates : ℕ → Rate} {χ : Direction → ℝ} {P₀ : Pair → ℝ}
namespace PowerWeight
open Approximation
variable {seq seq' : ℕ → Velocity → ℝ}
variable (j₀ : ℕ)

def charge (K : ℝ) (m : ℕ) (f : Velocity → ℝ) :=
  K * (1 + information f)^m * (1 + Relaxation.moment (2*(j₀+1)) f)^m * (1 + (info j₀) f)

/-- An eventual upper bound along the cutoff sequence. The sphere
inequality for the limiting kernel suffices if one can establish this
bound by passage to the limit in the collision integrals. -/
def WorkBound (b : Angular) (γ ν₀ K : ℝ) (m : ℕ) : Prop :=
  ∀ ⦃C a L : ℝ⦄ ⦃f : Velocity → ℝ⦄, Datum f C a L →
    ∀ (hν : 0 < ν₀), ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
      (∫ x, (weight j₀) (before x).1 * variation γ f x
        ∂(full (tilted b (π/2) hν (stepSize_range zero_lt_one n).1) γ).law) ≤
          (charge j₀) K m f + ε

theorem weighted_testing_int (h : Test φ ψ K) (hf : Datum f C a L)
    (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (fun x => (weight j₀) (before x).1 * testing γ f φ ψ x) (full b γ).law := by
  have hr := responseCost_nonneg hf.slice.logControl.nonneg γ C
  have hk := h.nonneg
  have hm := ((weight_continuous j₀).measurable.comp measurable_fst.fst).mul
    (testing_measurable hf γ h.vector h.scalar)
  refine cutoff_integrable (m₀ := (j₀+1)+2) hc hf.decay hγ hm
    (by positivity : 0 ≤ (responseCost γ C L + 2*C^2)*K) ?_
  intro x
  have hw : (weight j₀) x.1.1 ≤ pairSize x.1 ^ (j₀+1) :=
    pow_le_pow_left₀ (linearEnergy_pos _).le (pairSize_left x.1) _
  rw [abs_mul,abs_of_pos ((weight_pos j₀) _)]
  refine (mul_le_mul hw (h.bound hf.slice γ x) (abs_nonneg _) (pow_nonneg (pairSize_pos _).le _)).trans_eq ?_
  rw [pow_add]
  ring

theorem weighted_variation_int (hf : Datum f C a L) (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (fun x => (weight j₀) (before x).1 * variation γ f x) (full b γ).law := by
  rw [variation_eq]
  exact (weighted_testing_int j₀) (information_test hf) hf hc hγ

theorem nested_weight (W : Rate) (P : Event → ℝ) (v : Velocity) :
    nested W (fun x => (weight j₀) (before x).1 * P x) v = (weight j₀) v * nested W P v := by
  unfold nested
  simp only [before]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  ring

theorem weighted_action (h : Test φ ψ K) (hf : Datum f C a L) (hb : b.Folded)
    (hc : b.Cutoff) (hγ : VerySoft γ) :
    Integrable (fun v => (weight j₀) v * action φ ψ (Q (full b γ) f f) v) ∧
    (∫ v, (weight j₀) v * action φ ψ (Q (full b γ) f f) v) =
      ∫ x, (weight j₀) (before x).1 * testing γ f φ ψ x ∂(full b γ).law := by
  have hi := (weighted_testing_int j₀) h hf hc hγ
  have hm := testing_measurable hf γ h.vector h.scalar
  have hg := (law_criterion _ _).mp (h.integrable hf hc hγ)
  have he : nested (full b γ) (fun x => (weight j₀) (before x).1 * testing γ f φ ψ x) =ᵐ[volume]
      fun v => (weight j₀) v * action φ ψ (Q (full b γ) f f) v := by
    filter_upwards [hg.prod_right_ae] with v hv
    have hu := (impact_integrable b γ v (section_measurable hm v)).mpr hv
    have hh := impact_integral b γ v (section_measurable hm v)
    rw [integral_prod_symm _ hu] at hh
    rw [(nested_weight j₀)]
    exact congrArg ((weight j₀) v * ·)
      (((integral_prod _ hv).symm.trans hh.symm).trans (testing_angle hf hb hc hγ v φ ψ))
  exact ⟨(nested_int hi).congr he,(integral_congr_ae he.symm).trans (integral_nested hi)⟩

end PowerWeight
end Fisher
end FengWangKac.Boltzmann
