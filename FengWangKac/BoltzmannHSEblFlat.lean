import FengWangKac.BoltzmannHSEblPrice

/-! # One scale and one modulus for all times away from the initial slice -/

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

variable (Δ : Layout ν₀)

theorem wait_short (hs : t < s) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ a ≥ s, t ≤ a-Δ.wait r*r^ν₀ := by
  filter_upwards [small_cost Δ.time (sub_pos.mpr hs) 1,self_mem_nhdsWithin] with r he hr
  intro a ha
  rw [one_mul] at he
  rw [Layout.wait,← Real.rpow_add (mem_Ioi.mp hr),show -Δ.e+ν₀ = ν₀-Δ.e by ring]
  linarith

theorem gap_uniform (H₀ : Patch u ν₀ X Δ.α t τ) (hs : t < s) :
    ∃ R > (0:ℝ), ∀ r ∈ Ioc 0 R, ∀ a ∈ Icc s τ, ∀ h : Velocity, ‖h‖ ≤ r →
      maximum X (gap r h) u a ≤ (H₀.M+1)*r^(3+Δ.δ/4) := by
  apply mem_nhdsGT_iff_exists_Ioc_subset.mp
  filter_upwards [Δ.separated,Δ.enlarged,(forcing_low Δ H₀).unit,
    (damped_low Δ H₀).unit,wait_short Δ hs] with r hp hr hf hd he
  intro a ha h hh
  have hr' := hp.positive
  have hu : r ≤ 1 := by linarith [hp.short,hp.unit]
  have hk : 0 < Δ.wait r := by unfold Layout.wait; positivity
  exact (H₀.waited hp hr hh hk (he a ha.1) ha.2).trans
    (Δ.gained_power hr' hu (zero_le_one.trans H₀.size) hd hf)

theorem oscillation_uniform (H₀ : Patch u ν₀ (X+1) Δ.α t τ) (hs : t < s) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∀ a ∈ Icc s τ, Oscillation (u a) X C R (Δ.δ/4) := by
  obtain ⟨R,hR,hr⟩ := gap_uniform Δ H₀ hs
  refine ⟨H₀.M+1,by linarith [H₀.size],R,hR,?_⟩
  intro a ha r he x hx y hy hxy
  have hd := H₀.density ⟨hs.le.trans ha.1,ha.2⟩
  have hh (x y : Velocity) (hx : ‖x‖ ≤ X) (hg : ‖y-x‖ ≤ r) :
      sample (cone r) (u a) x - sample (cone r) (u a) y ≤ (H₀.M+1)*r^(3+Δ.δ/4) := by
    have h₀ := (at_height hd (probe_gap he.1 hg) H₀.base.high x).trans (hr _ he _ ha _ hg)
    rw [tapered,gate,loc_one (by linarith : ‖x‖ ≤ X+1-1),one_pow,one_mul,
      gap_sample hd he.1] at h₀
    exact h₀
  exact abs_sub_le_iff.mpr ⟨hh x y hx (by rwa [norm_sub_rev]),hh y x hy hxy⟩

theorem flat_uniform (H₀ : Patch u ν₀ (X+1) Δ.α t τ) (hs : t < s) :
    ∃ C > (0:ℝ), ∃ R > (0:ℝ), ∀ a ∈ Icc s τ, Flat (u a) X C R (Δ.δ/4) := by
  obtain ⟨C,hC,R,hR,ho⟩ := oscillation_uniform Δ H₀ hs
  exact ⟨_,div_pos hC unitArea_pos,R,hR,fun a ha => (ho _ ha).flat hC.le⟩

end Interior
end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
