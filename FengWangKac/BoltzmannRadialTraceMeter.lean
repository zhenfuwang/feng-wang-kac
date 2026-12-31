import FengWangKac.BoltzmannRadialIntegrated
import FengWangKac.BoltzmannRightPeakStrict

/-! # An integrable envelope from the lower limit of radial dissipations -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RadialTrace
open Fisher RightPeak

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Comparison
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {P₂ : Powers γ ν₀ A}
variable {p₁' p₂' α₂ θ₂' θ₃ z'₀ z'₁ z'₂ J₀' a₂ a₃ u₁ u₂ F₀ F₂ F₃ G₀ G₂ G₃ h₂ h₃ : ℝ}
variable {U₀' : Frame} {S₀ : Shell} {x₁ : Event} {n₂ : ℕ}

def meter (S : Scheme b γ f) (n : ℕ) (t : ℝ) :=
  Radial.diss (S.law n) (exponent γ n) (S.path n (max 0 t))

theorem meter_nn (S : Scheme b γ f) (n : ℕ) (t : ℝ) : 0 ≤ meter S n t :=
  Radial.diss_nn _ _ (S.positive n (le_max_left _ _))

theorem meter_cont (S : Scheme b γ f) (n : ℕ) : Continuous (meter S n) := by
  refine continuous_iff_continuousAt.mpr (fun t => ?_)
  let T := max 0 t + 1
  have ht : max (0:ℝ) t < T := lt_add_one _
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T ((le_max_left _ _).trans ht.le)
  have hc := Radial.diss_continuous hu (S.first_law n).folded (S.kinetic n)
  have hh : Continuous (fun s : ℝ => max 0 s) := continuous_const.max continuous_id
  exact (hc (max 0 t) ⟨le_max_left _ _,ht.le⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hh.tendsto t,
      ((hh.tendsto t).eventually (gt_mem_nhds ht)).mono fun _ h => ⟨le_max_left _ _,le_of_lt h⟩⟩)

theorem meter_bound (S : Scheme b γ f) (n : ℕ) (ht : 0 ≤ T) :
    (∫ t in Ioc 0 T, meter S n t) ≤ 2*information f := by
  obtain ⟨_,_,_,_,_,hu⟩ := S.regular n T ht
  obtain ⟨_,_,_,_,hp,_⟩ := S.angular n
  have he := Radial.estimate hu hp (S.kinetic n) (S.gap n) (Scheme.square γ n)
    (right_mem_Icc.mpr ht)
  rw [S.initial,intervalIntegral.integral_of_le ht] at he
  refine le_trans (le_of_eq (integral_congr_ae ?_)) he
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht'
  rw [meter,max_eq_right ht'.1.le]

def budget (S : Scheme b γ f) (φ : ℕ → ℕ) (t : ℝ) :=
  liminf (fun n => ENNReal.ofReal (meter S (φ n) t)) atTop

theorem budget_meas (S : Scheme b γ f) (φ : ℕ → ℕ) : Measurable (budget S φ) :=
  Measurable.liminf (f := fun n t => ENNReal.ofReal (meter S (φ n) t))
    (fun n => (meter_cont S (φ n)).measurable.ennreal_ofReal)

theorem budget_bound (S : Scheme b γ f) (φ : ℕ → ℕ) :
    (∫⁻ t in Ioi (0:ℝ), budget S φ t) ≤ ENNReal.ofReal (2*information f) := by
  refine infinite_time (budget_meas _ _) fun T hT => ?_
  refine (lintegral_liminf_le (fun n =>
    (meter_cont S (φ n)).measurable.ennreal_ofReal)).trans
    (liminf_le_of_frequently_le (Eventually.of_forall (fun n => ?_)).frequently)
  have hi := (meter_cont S (φ n)).integrableOn_Icc (μ := volume) (a := 0) (b := T)
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ (meter_nn S _))]
  exact ENNReal.ofReal_le_ofReal (meter_bound S _ hT)

end RadialTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
