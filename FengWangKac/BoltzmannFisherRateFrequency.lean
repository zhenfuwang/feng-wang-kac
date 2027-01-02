import FengWangKac.BoltzmannFisherRateOften

/-! # Positive time occupancy of the thin plate bound in every short backward interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
open LocalMass
namespace LocalMass.Kato.InteriorTrace
open Frozen Fisher.LocalCap

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {Q N₀ R₀' H₀ θ₀' ξ₀ V E E₀ F₁ G₀ U₀ : ℝ}
variable {j q θ₀ c₀ C₀ η₀ r₀ δ₀ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {L₀ A₁ J₀ Y₀ H₁ H₂ H₃ δ₁ : ℝ}
namespace FisherRate
open LocalMass.Interior CriticalBand Sharp.Rosenthal
open LocalFisher LossWindow CapMass
open Appendix.Regularized

open RibbonPatch

def Frequent (u : ℝ → Velocity → ℝ) (s T κ ν δ η J d : ℝ) :=
  ∃ μ > (0:ℝ), ∃ a > (0:ℝ), ∀ r ∈ Ioc (0:ℝ) a, ∀ t ≤ T, s ≤ t-d*r^ν →
    ∃ E : Set ℝ, MeasurableSet E ∧ E ⊆ Ioo (t-d*r^ν) t ∧
      μ*r^ν ≤ volume.real E ∧ ∀ z ∈ E, Level (u z) κ δ η J r

/-- Each fixed duration may have its own aperture and its own strictly
positive fraction of good times. No uniformity as the duration decreases. -/
def Frequency (u : ℝ → Velocity → ℝ) (s T κ ν : ℝ) :=
  ∀ δ > (0:ℝ), ∀ η > (0:ℝ), ∀ d > (0:ℝ), ∃ J ≥ (1:ℝ), Frequent u s T κ ν δ η J d

theorem Often.frequency (h : Often u s T κ ν) : Frequency u s T κ ν := by
  intro δ hδ η hη d hd
  obtain ⟨J,hJ,h⟩ := h δ hδ η hη _ (half_pos hd)
  refine ⟨J,hJ,d/2,half_pos hd,1,one_pos,?_⟩
  intro r hr t ht hs
  obtain ⟨F,hF,hfin,h₁,h₂⟩ := h r hr.1
  let I := Ioo (t-d*r^ν) t
  refine ⟨I \ F,measurableSet_Ioo.diff hF,diff_subset,?_,fun z hz =>
    h₂ z (Ioo_subset_Ioo hs ht hz.1) hz.2⟩
  have h₃ := (measureReal_mono (μ := volume) (inter_subset_right (s := I) (t := F)) hfin).trans h₁
  have h₄ := measureReal_diff_add_inter (μ := volume) (s := I) hF measure_Ioo_lt_top.ne
  have hr' := hr.1
  have h₅ : volume.real I = d*r^ν := by
    rw [show I = Ioo (t-d*r^ν) t from rfl,Real.volume_real_Ioo_of_le (sub_le_self _ (by positivity)),
      sub_sub_cancel]
  linarith only [h₃,h₄,h₅]

theorem prepare (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Charges b ν₀ G)
    (hε : 0 < ε) (hd : 0 < d) (hw : Frequency u s T κ ν₀) :
    ∃ δ η J ξ, Margin l D ν₀ G ε δ η J ξ ∧
      Frequent u s T κ ν₀ δ η J d := by
  let a := bandFloor l ν₀*ε/4
  have ha : 0 < a := div_pos (mul_pos (bandFloor_pos hb.lower_pos _) hε) (by norm_num)
  have hG := zero_lt_one.trans_le hg.size
  have hD := hb.upper_pos
  let δ := a/(G*(π*4/3))
  have hδ : 0 < δ := by unfold δ; positivity
  let η := a/(D*512)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨J,hJ,h⟩ := hw δ hδ η hη d hd
  refine ⟨δ,η,J,2*a,⟨hδ,hJ,by positivity,?_⟩,h⟩
  have h1 : G*(π*4/3*δ) = a := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (by positivity)
  have h2 : D*512*η = a := mul_div_cancel₀ _ (by positivity)
  rw [h1,h2]
  unfold a
  linarith

end FisherRate
end LocalMass.Kato.InteriorTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
