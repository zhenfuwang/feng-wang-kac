import FengWangKac.BoltzmannPeakSeriesPower

/-! # Covering a left time interval by the intrinsic dyadic windows -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace PeakSeries
open Appendix.Regularized LocalMass LocalMass.Interior LocalMass.Kato
open Fisher Fisher.LocalCap
open Higher (basis)
open LogPeak MassTime
variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {H Z : ℝ} {ψ χ : Velocity → ℝ} {W : Rate}
variable {y z z' X Y h j τ₀ s₀ t₀ : ℝ} {V : Spin} {F J : Event → ℝ}
variable {B₂ B₃ Bₙ H₀ C₀ L₀ D₀ U₀ K₀ K₁ K₂ m₀ ℓ a₀ a₁ a₂ δ₀ ρ₀ τ₁ μ₀ Λ₀ : ℝ}
variable {k : ℕ}
variable {R₀ R₁ C₁ d₀ d₁ z₀ Y₀ Y₁ P₀ P₁ N₀ N₁ b₀ b₁ t₁ : ℝ}
variable {T₀ T₁ t₂ ρ₁ C₂ κ : ℝ} {H₁ H₂ : ℝ → ℝ}
variable {r₀ R₂ p q G z₁ z₂ : ℝ} {X₀ : ℕ → Velocity} {V₀ : ℕ → ℝ}

def band (T D : ℝ) := Icc (max 0 (T-D)) (T-D/8)

theorem locations (h : t ∈ band T D) :
    t ∈ Icc 0 T ∧ T-t ≤ D ∧ D ≤ 8*(T-t) := by
  have he := (max_le_iff.mp h.1)
  exact ⟨⟨he.1,by linarith only [he.2,h.2]⟩,by linarith only [he.2],
    by linarith only [h.2]⟩

theorem band_measure (hD : 0 < D) (T : ℝ) : volume.real (band T D) ≤ D := by
  rw [band,Real.volume_real_Icc]
  exact max_le (by linarith only [le_max_right (0:ℝ) (T-D),hD]) hD.le

theorem cover (h₀ : d ≤ V₀ 0) (hh : ∀ i, V₀ i ≤ 8*V₀ (i+1))
    (ht : Tendsto V₀ atTop (𝓝 0)) :
    Ioo (max 0 (T-d)) T ⊆ ⋃ i, band T (V₀ i) := by
  intro t ht'
  have h := max_lt_iff.mp ht'.1
  have he : ∃ i, V₀ i < T-t := (ht.eventually (gt_mem_nhds (sub_pos.mpr ht'.2))).exists
  let n := Nat.find he
  have hn : V₀ n < T-t := Nat.find_spec he
  have hn' : n ≠ 0 := by
    intro e
    rw [e] at hn
    linarith only [h₀,h.2,hn]
  have hp : T-t ≤ V₀ (n-1) := le_of_not_gt (Nat.find_min he (show n-1 < n by omega))
  have hq := hh (n-1)
  rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hq
  exact mem_iUnion.mpr ⟨n-1,max_le h.1.le (by linarith only [hp]),by linarith only [hn,hq]⟩

theorem first (hf : Density f) (hk : 0 < κ) (hc : 0 < c) (ν : ℝ) :
    c/2 ≤ window c ν κ f 0 := by
  have h₀ : peak f κ 0 ≤ 1 := ciSup_le fun x => by
    simpa only [MassTime.radius,pow_zero] using CriticalTrace.pressure_one hf hk x
  have h₁ : level f κ 0 ≤ 2 := by unfold level; linarith
  rw [window,duration,show MassTime.radius 0 = 1 by simp [MassTime.radius],Real.one_rpow,mul_one]
  exact div_le_div_of_nonneg_left hc.le (level_pos hf hk _) h₁

theorem bands (hf : Density f) (hk : 0 < κ) (hc : 0 < c) (hν : 0 < ν₀)
    (hu : κ+ν₀ < 3) (T : ℝ) :
    Ioo (max 0 (T-c/2)) T ⊆ ⋃ i, band T (window c ν₀ κ f i) :=
  cover (first hf hk hc ν₀) (window_step hf hk hc hu) (window_limit hf hk hc hν)

end PeakSeries
end FengWangKac.Boltzmann.Continuation.Viscosity
