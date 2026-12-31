import Mathlib.Topology.MetricSpace.Holder
import FengWangKac.BoltzmannHSEbbBounds

/-! # A canonical locally Hölder representative at almost every endpoint time -/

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

def LocalHolder (g : Velocity → ℝ) (δ : ℝ) : Prop :=
  ∀ X ≥ (0:ℝ), ∃ M ≥ (1:ℝ), Controlled g X M δ

theorem Controlled.restrict (hg : Controlled g X M δ) (hY : Y ≤ X) : Controlled g Y M δ :=
  ⟨fun x hx => hg.1 x (hx.trans hY),
    fun x hx y hy => hg.2 x (hx.trans hY) y (hy.trans hY)⟩

theorem Controlled.holder (hg : Controlled g X M δ) (hM : 0 ≤ M) (hδ : 0 ≤ δ) :
    HolderOnWith M.toNNReal δ.toNNReal g (closedBall 0 X) := by
  intro x hx y hy
  rw [mem_closedBall,dist_zero_right] at hx hy
  rw [edist_dist,edist_dist,Real.dist_eq,dist_eq_norm,ENNReal.coe_nnreal_eq,
    Real.coe_toNNReal _ hM,Real.coe_toNNReal _ hδ,ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg _) hδ,← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hg.2 _ hx _ hy)

theorem LocalHolder.continuous (hg : LocalHolder g δ) (hδ : 0 < δ) :
    Continuous g := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨M,hM,h⟩ := hg (‖x‖+1) (by positivity)
  have hc := (h.holder (zero_le_one.trans hM) hδ.le).continuousOn
    (Real.toNNReal_pos.mpr hδ)
  exact hc.continuousAt (closedBall_mem_nhds_of_mem (by rw [mem_ball,dist_zero_right]; linarith))

theorem holder_ae (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) (Δ : Layout ν₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), LocalHolder (value (u t)) (Δ.δ/4) := by
  have hh := ae_all_iff.mpr (fun n : ℕ => oscillation_ae hl hb hu hγ
    (show 0 ≤ (n:ℝ)+2 by positivity) Δ)
  filter_upwards [hh,ae_restrict_mem measurableSet_Ioi] with t h ht
  intro X _
  obtain ⟨n,hn⟩ := exists_nat_ge X
  obtain ⟨C,hC,R,hR,hs⟩ := h n
  obtain ⟨M,hM,hg⟩ := (hs.flat hC.le).control (hl.density t (mem_Ioi.mp ht).le)
    (div_nonneg hC.le unitArea_pos.le) (div_pos Δ.positive (by norm_num)) hR
  exact ⟨M,hM,hg.restrict hn⟩

theorem endpoint (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1/2) (hγ : γ = -2-2*ν₀) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ g : Velocity → ℝ, g =ᵐ[volume] u t ∧
      Continuous g ∧ LocalHolder g (ν₀^2/4000000) := by
  let Δ := layout hb.exponent.1 hu
  filter_upwards [holder_ae hl hb hu hγ Δ,ae_restrict_mem measurableSet_Ioi] with t hg ht
  have hd : Δ.δ/4 = ν₀^2/4000000 := by
    change ν₀^2/10^6/4 = _
    ring
  exact ⟨_,value_ae (hl.density t (mem_Ioi.mp ht).le),
    hg.continuous (div_pos Δ.positive (by norm_num)),hd ▸ hg⟩

end LocalMass
end FengWangKac.Boltzmann.Continuation.Viscosity
