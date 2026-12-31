import FengWangKac.BoltzmannCriticalTraceSummed

/-! # Summability of the weighted cap masses on regular slices -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace CriticalTrace
open LocalMass LocalMass.Interior CapMass

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ₀ γ' W : ℝ}
variable {z y h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {F₁ G₁ : Ω → ℝ}
variable {p₁ p₂ α₁ θ₁ J₁ K₁ M₁ q₁ h δ₁ z₁ z₂ : ℝ} {Z₁ : ℝ → ℝ}
variable {χ η₁ a₁ ℓ z₀' X₁ J₂ θ₂ ι₁ ι₂ P₁ : ℝ} {ξ₁ : Velocity}
open Partial.Smoothing
variable {π₁ : CapMass.Powers κ ν₀ j}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}
open LocalMass.Kato
open LocalMass.Kato.InteriorTrace
open MassTime (radius_pos radius_one twice)
variable {W₂ : ℕ → ℝ} {N₂ : ℕ}

theorem from_growth (hl : S.Limit φ u) (ht : 0 ≤ t)
    (h : Growth (u t) 0 K j) (hk : 0 < κ) (hj : κ < j)
    (hn : 0 < n) (hq : 0 < q) : Summed (u t) κ n q := by
  obtain ⟨E,hE,hE'⟩ := exists_between hj
  have he := hk.trans hE
  obtain ⟨M,hM,hm⟩ := hl.moment n hn
  obtain ⟨r,hr,hh⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (h.light hl ht he hE' n one_pos)
  let C := max 1 (3^n*M/r^E)
  have hc : 1 ≤ C := le_max_left _ _
  have hp := one_pos.trans_le hc
  refine ⟨fun i => C*(MassTime.radius i)^(E-κ),
    fun i => mul_nonneg hp.le (Real.rpow_nonneg (radius_pos i).le _),
    fun i x => ?_,geometric hp (sub_pos.mpr hE) hq⟩
  have h₁ := radius_pos i
  dsimp only
  rw [mul_assoc,← Real.rpow_add h₁,sub_add_cancel]
  rcases le_total (MassTime.radius i) r with hi|hi
  · exact (hh (show MassTime.radius i ∈ Ioc (0:ℝ) r from ⟨h₁,hi⟩) x).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))
  exact (position_cost (hl.density _ ht) h₁ (radius_one _) (hm _ ht) x).trans
    (((div_le_iff₀ (Real.rpow_pos_of_pos hr E)).mp
      (show 3^n*M/r^E ≤ C from le_max_right _ _)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le hi he.le) hp.le))

theorem from_classical (hl : S.Limit φ u) (hf : Datum f C a L)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hg : Fisher.SphereGap (unfolded b) Λ)
    (hd : γ^2 ≤ 4*Λ) (he : κ = -(γ+ν₀)) (hk : 2 ≤ κ)
    (hi : CriticalTrace.Indices κ ν₀ n m)
    (h : ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t) (ht : 0 < t) (hq : 0 < q) :
    Summed (u t) κ n q := by
  obtain ⟨M,hM⟩ := (CapMass.slice_iff hl hf hb hg hd he hk).mpr h t ht
  have h' := CapMass.of_bounded (hl.density t ht.le)
    (hM.mono fun _ hv => hv.trans (le_max_left M 0)) (le_max_right M 0) (le_refl 3)
  exact from_growth hl ht.le h' (by linarith) (by linarith [S.soft.1,hb.exponent.1]) hi.1 hq

end CriticalTrace
end FengWangKac.Boltzmann.Continuation.Viscosity
