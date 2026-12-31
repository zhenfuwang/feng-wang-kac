import FengWangKac.BoltzmannHSEbyWait

/-! # An additive interior regularity step for physical endpoint solutions -/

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


namespace Bootstrap

variable {j j₀ : Direction → ℝ}

open scoped Classical
theorem flat_gain (Δ : Plan ν₀) (H₀ : Region u ν₀ (X+1) δ t τ)
    (hs : t < s) (hε : ε ≤ δ+Δ.gain/2) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∀ a ∈ Icc s τ, Flat (u a) X C R ε := by
  obtain ⟨R,hR,hr⟩ := H₀.gap_uniform Δ hs hε
  refine ⟨_,div_pos zero_lt_one unitArea_pos,R,hR,fun a ha => ?_⟩
  suffices ho : Oscillation (u a) X 1 R ε from ho.flat zero_le_one
  intro r he x hx y hy hxy
  have hd := H₀.density ⟨hs.le.trans ha.1,ha.2⟩
  have hh (x y : Velocity) (hx : ‖x‖ ≤ X) (hg : ‖y-x‖ ≤ r) :
      sample (cone r) (u a) x - sample (cone r) (u a) y ≤ r^(3+ε) := by
    have h₀ := (at_height hd (probe_gap he.1 hg) H₀.base.high x).trans (hr _ he _ ha _ hg)
    rw [tapered,gate,loc_one (by linarith : ‖x‖ ≤ X+1-1),one_pow,one_mul,
      gap_sample hd he.1] at h₀
    exact h₀
  rw [one_mul]
  exact abs_sub_le_iff.mpr ⟨hh x y hx (by rwa [norm_sub_rev]),hh y x hy hxy⟩

theorem improve (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X)
    (Δ : Plan ν₀) (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hε : ε ∈ Ioc 0 (δ+Δ.gain/2))
    (ht : 0 ≤ t) (hs : t < s) (hτ : 0 ≤ τ) (hp : Parabolic u (X+7) δ C t τ) :
    ∃ M ≥ (1:ℝ), Parabolic u X ε M s τ := by
  rw [show X+7 = X+2+1+4 by ring] at hp
  obtain ⟨H₀⟩ := region hl hb hu hγ (by linarith : 1 ≤ X+2+1) ht hτ hd hp
  obtain ⟨N,hN,R,hR,he⟩ := flat_gain Δ H₀ hs hε.2
  exact parabolic hl (ht.trans hs.le) hN.le hR hε.1 he

theorem enlarge_order (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (hX : 0 ≤ X)
    (Δ : Plan ν₀) (hd : δ ∈ Ioc (0:ℝ) (1/2)) (hε : ε ∈ Ioc 0 (δ+Δ.gain/2)) :
    RegularTimes u (X+7) δ ⊆ RegularTimes u X ε := by
  rintro a ⟨t,τ,ht,ha,C,_,hp⟩
  obtain ⟨s,hs,hs'⟩ := exists_between ha.1
  refine ⟨s,τ,ht.trans hs.le,⟨hs',ha.2⟩,?_⟩
  exact improve hl hb hu hγ hX Δ hd hε ht hs (ht.trans (ha.1.trans ha.2).le) hp

end Bootstrap
end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
