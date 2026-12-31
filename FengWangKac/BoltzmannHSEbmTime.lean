import FengWangKac.BoltzmannHSEblFlat

/-! # Interpolation from spatial flatness and Lipschitz continuity in total variation -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace LocalMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}

variable {p q : Pair} {δ₀ R₀ C₀ C₁ κ₀ : ℝ}
open Fisher.LocalCap

variable {F₀ : Velocity → ℝ} {U : Frame}

open scoped NNReal
variable {Q Y₀ V₀ R₁ N₀ : ℝ → ℝ} {k₀ : ℝ≥0} {α₀ ρ₁ δ₁ ε₁ η₀ a₁ b₀ b₁ : ℝ}


namespace Interior

theorem mean_time (hf : Density f) (hg : Density g) (hL : 0 ≤ L) (hr : 0 < r)
    (ht : velocityL1 f g ≤ L*r^(3+δ)) (x : Velocity) :
    |mean r f x - mean r g x| ≤ L/unitArea * r^δ := by
  have ha := unitArea_pos
  rw [mean,mean,← sub_div,abs_div,abs_of_pos (area_pos hr)]
  refine le_trans (div_le_div₀ (by positivity)
    (((probe_cone hr).sample_dist hf hg x).trans ht) (by positivity) (area_lower hr)) ?_
  rw [Real.rpow_add hr,show r^(3:ℝ) = r^3 by norm_num]
  exact le_of_eq (by field_simp)

theorem parabolic_step (hf : Density f) (hg : Density g)
    (h₁ : Flat f (X+2) C R δ) (h₂ : Flat g (X+2) C R δ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hδ : 0 < δ)
    (hr : r ∈ Ioc 0 R) (hu : r ≤ 1) (ht : velocityL1 f g ≤ L*r^(3+δ))
    (hx : ‖x‖ ≤ X) (hy : ‖y‖ ≤ X) (he : ‖x-y‖ ≤ r) :
    |value f x - value g y| ≤ (2*sumCost C δ + C + L/unitArea)*r^δ := by
  have h₃ := h₁.approx hf hC hδ hr hu hx
  have h₄ := h₂.approx hg hC hδ hr hu hy
  have h₅ := h₁ _ hr x (by linarith) y (by linarith) he
  have h₆ := mean_time hf hg hL hr.1 ht y
  rw [abs_sub_comm] at h₄
  refine (abs_sub_le _ (mean r f x) _).trans (le_trans (add_le_add h₃
    ((abs_sub_le _ (mean r f y) _).trans (add_le_add h₅
      ((abs_sub_le _ (mean r g y) _).trans (add_le_add h₆ h₄))))) ?_)
  exact le_of_eq (by ring)

def Parabolic (u : ℝ → Velocity → ℝ) (X δ M s τ : ℝ) : Prop :=
  (∀ a ∈ Icc s τ, ∀ x, ‖x‖ ≤ X → value (u a) x ∈ Icc 0 M) ∧
  ∀ a ∈ Icc s τ, ∀ c ∈ Icc s τ, ∀ x, ‖x‖ ≤ X → ∀ y, ‖y‖ ≤ X →
    ∀ r > (0:ℝ), ‖x-y‖ ≤ r → |a-c| ≤ r^(3+δ) →
      |value (u a) x - value (u c) y| ≤ M*r^δ

theorem parabolic (hl : S.Limit φ u) (hs : 0 ≤ s) (hC : 0 ≤ C) (hR : 0 < R)
    (hδ : 0 < δ) (h : ∀ a ∈ Icc s τ, Flat (u a) (X+2) C R δ) :
    ∃ M ≥ (1:ℝ), Parabolic u X δ M s τ := by
  let r₀ := min R 1
  have hr : r₀ ∈ Ioc 0 R := ⟨lt_min hR zero_lt_one,min_le_left _ _⟩
  have hu : r₀ ≤ 1 := min_le_right _ _
  have hp := hr.1
  let B := sumCost C δ * r₀^δ + 1 / area r₀
  let M := max (max 1 B) (max (2*sumCost C δ + C + S.modulus/unitArea) (B/r₀^δ))
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₀ : B ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₁ : 2*sumCost C δ+C+S.modulus/unitArea ≤ M :=
    (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : B/r₀^δ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hh {a : ℝ} (ha : a ∈ Icc s τ) {x : Velocity} (hx : ‖x‖ ≤ X) :=
    (h a ha).bounded (hl.density a (hs.trans ha.1)) hC hδ hr hu hx
  refine ⟨M,hM,(fun _ ha _ hx => ⟨(hh ha hx).1,(hh ha hx).2.trans h₀⟩),?_⟩
  intro a ha c hc x hx y hy r he hd ht
  rcases le_total r r₀ with w|w
  · have ha' := hs.trans ha.1
    have hc' := hs.trans hc.1
    have hi := (hl.lipschitz ha' hc').trans
      (mul_le_mul_of_nonneg_left ht S.modulus_pos.le)
    exact (parabolic_step (hl.density a ha') (hl.density c hc') (h _ ha) (h _ hc)
      hC S.modulus_pos.le hδ ⟨he,w.trans hr.2⟩ (w.trans hu) hi hx hy hd).trans
      (mul_le_mul_of_nonneg_right h₁ (by positivity))
  have hx' := hh ha hx
  have hy' := hh hc hy
  have he' := ((div_le_iff₀ (by positivity : 0 < r₀^δ)).mp h₂).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp.le w hδ.le) (by linarith : 0 ≤ M))
  exact (abs_sub_le_iff.mpr ⟨(sub_le_self _ hy'.1).trans hx'.2,
    (sub_le_self _ hx'.1).trans hy'.2⟩).trans he'

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
