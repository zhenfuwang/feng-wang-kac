import FengWangKac.BoltzmannTransversePeakDisks

/-! # Localizing the return near a maximum and choosing the angular resolution -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Transverse
open Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ P₁ Y₀ b₁ u₀ H₁ H₂ H₃ δ₁ : ℝ}
variable {d₂ d₃ j₁ k₁ μ₁ μ₂ e₁ e₂ e₃ p₁ p₂ p₃ z₁ z₂ r₁ : ℝ}
variable {Ω Ω' : Set Velocity} {u₁ u₂ e₁' e₂' : Velocity} {a₂ b₂ c₂ h₃ : ℝ}
variable {G₁ G₂ G₃ : ℝ} {μ : Measure Velocity}
namespace Peak
open Morrey
variable {j₀ : ℕ} {i₁ i₂ i₃ i₄ : Fin n} {θ : Fin n → ℝ}
variable {ξ₀' : Spin} {w₀ : Frame} {u₃ : ℝ → ℝ} {X₁ V₀ W₀ U₁ Y₁ c₁ a₁ : ℝ}

def window (f : Velocity → ℝ) (x : Velocity) (R : ℝ) (z : Velocity) := localPart x R f (x+z)
def sectionValue (f : Velocity → ℝ) (x : Velocity) (R a : ℝ) (w : Velocity) :=
  ∫ z in strip (incoming (x,w):Velocity) R a, window f x R z

theorem window_meas (hc : Continuous f) (x : Velocity) (R : ℝ) :
    Measurable (window f x R) :=
  (local_measurable hc x R).comp (measurable_const.add measurable_id)

theorem section_meas (hc : Continuous f) (x : Velocity) (R a : ℝ) :
    Measurable (sectionValue f x R a) := by
  have hm := (inc_meas x R a).mul ((window_meas hc x R).comp measurable_snd)
  have he : sectionValue f x R a = fun w => ∫ z, incidence x R a w z * window f x R z := by
    funext w
    rw [sectionValue,← integral_indicator (strip_meas _ _ _)]
    apply integral_congr_ae
    filter_upwards with z
    unfold incidence
    by_cases h : z ∈ strip (incoming (x,w):Velocity) R a <;> simp [h]
  rw [he]
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem window_expected (hf : PositiveDensity f) (hc : Continuous f) (x : Velocity) (R : ℝ) :
    Expected volume (window f x R) (Morrey.mass x R f) := by
  refine ⟨((measurePreserving_add_left volume x).integrable_comp
    (local_measurable hc x R).aestronglyMeasurable).mpr (local_expected hf _ _).integrable,?_⟩
  unfold window
  rw [integral_add_left_eq_self]
  exact le_rfl

def Resolves (f : Velocity → ℝ) (x : Velocity) (R a : ℝ) : Prop :=
  ∀ y ∈ closedBall (0:Velocity) R, ∀ z ∈ closedBall y (a/2), z ∈ closedBall (0:Velocity) R →
    f (x+y)-f x/8 ≤ window f x R z

theorem resolution (hf : PositiveDensity f) (hc : Continuous f) (x : Velocity) (R : ℝ)
    (hr : 0 < r) (hM : 1 ≤ M) :
    ∃ n : ℕ, 0 < (n:ℝ) ∧ Resolves f x R (mesh M r n) := by
  have hp := hf.pos x
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0:Velocity) R).uniformContinuousOn_of_continuous
      (hc.comp ((continuous_const (y := x)).add continuous_id)).continuousOn) (f x/8) (by positivity)
  obtain ⟨n,hn⟩ := exists_nat_gt (r/δ)
  have hn' := lt_trans (by positivity : 0 < r/δ) hn
  have hm : mesh M r n/2 < δ := by
    have h : r/n < δ := (div_lt_iff₀ hn').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp hn)
    unfold mesh
    exact (div_le_self (by positivity) one_le_two).trans_lt
      ((div_le_self (by positivity) (by linarith : 1 ≤ 8*M)).trans_lt h)
  refine ⟨n,hn',?_⟩
  intro y hy z hz hz'
  have ht := hu z hz' y hy ((mem_closedBall.mp hz).trans_lt hm)
  change dist (f (x+z)) (f (x+y)) < f x/8 at ht
  rw [Real.dist_eq] at ht
  have h : x+z ∈ closedBall x R := by simpa [mem_closedBall,dist_comm x] using hz'
  rw [window,localPart,indicator_of_mem h]
  linarith only [(abs_lt.mp ht).1]

end Peak
end LocalMass.Transverse
end FengWangKac.Boltzmann.Continuation.Viscosity
