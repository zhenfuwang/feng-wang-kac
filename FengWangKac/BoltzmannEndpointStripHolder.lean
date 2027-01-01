import FengWangKac.BoltzmannEndpointStripBase

/-! # Spatial Hölder regularity of order one half on a common time interval -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace EndpointStrip
open LocalMass LocalMass.Interior LocalMass.Interior.Bootstrap
open LocalMass.Interior.Bootstrap.Flow
open Partial Partial.Smoothing
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {X Y : ℝ}

theorem iteration (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    (h : Strip u t τ) (hs : t < s) (hτ : s ≤ τ) (hX : 0 ≤ X)
    (Δ : Plan ν₀) (n : ℕ) :
    ∃ M ≥ (1:ℝ), Parabolic u X (Δ.orderAt n) M s τ := by
  induction n generalizing s X with
  | zero =>
    rw [Δ.initial]
    exact base hl hb hu hγ h hs hτ hX
  | succ n ih =>
    obtain ⟨r,hr,hr'⟩ := exists_between hs
    obtain ⟨C,_,hC⟩ := ih hr (hr'.le.trans hτ) (by linarith : 0 ≤ X+7)
    exact improve hl hb hu hγ hX Δ (Δ.target n) (Δ.step n) (h.1.trans hr.le) hr'
      (h.1.trans (hs.le.trans hτ)) hC

theorem half (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    (h : Strip u t τ) (hs : t < s) (hτ : s ≤ τ) (hX : 0 ≤ X) :
    ∃ M ≥ (1:ℝ), Parabolic u X (1/2) M s τ := by
  let Δ := plan hb.exponent.1 hu
  obtain ⟨n,hn⟩ := Δ.reaches
  rw [← hn]
  exact iteration hl hb hu hγ h hs hτ hX Δ n

theorem neighborhood (hr : r ∈ smoothTimes u) :
    ∃ s τ, r ∈ Ioo s τ ∧ Strip u s τ := by
  obtain ⟨d,hd,M,hM,hm⟩ := (Superlevel.regular_def hr.1).mp hr
  let e := min (d/2) r
  have he := lt_min (half_pos hd) hr.1
  refine ⟨r-e,r+e,⟨sub_lt_self _ he,lt_add_of_pos_right _ he⟩,
    sub_nonneg.mpr (min_le_right _ _),M,hM,?_⟩
  intro a ha
  apply hm
  rw [mem_ball,Real.dist_eq,abs_lt]
  have hd' : e < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  exact ⟨by linarith only [ha.1,hd'],by linarith only [ha.2,hd']⟩

theorem common (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀)
    (hr : r ∈ smoothTimes u) :
    ∃ s τ, 0 ≤ s ∧ r ∈ Ioo s τ ∧ ∀ X ≥ (0:ℝ), ∃ M ≥ (1:ℝ),
      Parabolic u X (1/2) M s τ := by
  obtain ⟨t,τ,ht,h⟩ := neighborhood hr
  obtain ⟨s,hs,hs'⟩ := exists_between ht.1
  exact ⟨s,τ,h.1.trans hs.le,⟨hs',ht.2⟩,
    fun _ hx => half hl hb hu hγ h hs (hs'.trans ht.2).le hx⟩

end EndpointStrip
end FengWangKac.Boltzmann.Continuation.Viscosity
