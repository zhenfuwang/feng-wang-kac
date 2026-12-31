import FengWangKac.BoltzmannMassTimeGrowth

/-! # Concentration tests for arbitrary representatives of the viscosity limit -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace MassTime
open RightPeak CapMass LocalMass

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
variable {P₂ : RightPeak.Powers γ ν₀ A}
variable {P₃ : ℕ → ℝ} {d₂ b₁ V W₁ E Q Y₁ K₂ L₀ L₁ : ℝ}

theorem choose (hγ : VerySoft γ) (hν : 0 < ν₀) (he : A = -γ-2) (hc : ν₀ < A) (hB : b₁ < 1) :
    ∃ P₂ : RightPeak.Powers γ ν₀ A, b₁ < P₂.q := by
  have ha := hν.trans hc
  have hu : A < 1 := by linarith [hγ.1]
  have hz := sub_pos.mpr hc
  obtain ⟨q,hh',hq'⟩ := exists_between (max_lt hu hB)
  obtain ⟨hq,hq₁⟩ := max_lt_iff.mp hh'
  have hq₀ := ha.trans hq
  have hh : A-ν₀ < (A-ν₀)/q :=
    (lt_div_iff₀ hq₀).mpr (mul_lt_of_lt_one_right hz hq')
  obtain ⟨p,hp,hp'⟩ := exists_between (lt_min hh (by linarith only [hu,hν] : A-ν₀ < 1))
  obtain ⟨θ,ht,ht'⟩ := exists_between ((lt_div_iff₀ hq₀).mp (hp'.trans_le (min_le_left _ _)))
  exact ⟨⟨p,q,θ,A-θ,by linarith,ha,hu,hp,hz.trans hp,hp'.trans_le (min_le_right _ _),
    hq,hq',ht,by linarith only [ht',hν],by linarith only [ht'],by ring⟩,hq₁⟩

theorem Budget.version (h : Budget u A b₁ s T r P)
    (hl : S.Limit φ u) (hs : 0 ≤ s) :
    Budget (Smoothing.version S φ) A b₁ s T r P := by
  intro R hR τ k X hτ hk ht hx hi
  refine h R hR τ k X hτ hk ht hx (fun y hy => ?_)
  obtain ⟨w,hw⟩ := hi y hy
  rw [Backward.average_congr (version_eq hl (hs.trans (hτ.trans hy.1)))] at hw
  exact ⟨w,hw⟩

theorem Sparse.version (h : Sparse u A b₁ s T E)
    (hl : S.Limit φ u) (hs : 0 ≤ s) :
    Sparse (Smoothing.version S φ) A b₁ s T E := by
  obtain ⟨M,B,hM,P,hp,hb,hh⟩ := h
  exact ⟨M,B,hM,P,hp,fun i => (hb i).imp_right (fun hc => hc.version hl hs),hh⟩

def Test (u : ℝ → Velocity → ℝ) (A s : ℝ) :=
  ∃ b₁ ∈ Ico A (1:ℝ), ∃ T > s, Average u A b₁ s T

theorem gain (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (hs : 0 ≤ s) (h : Test u (-γ-2) s) :
    ∃ j > -(γ+ν₀), ∃ K, Growth (u s) 0 K j := by
  obtain ⟨b₁,hb',T,hT,h⟩ := h
  obtain ⟨P₂,hp⟩ := choose S.soft hb.exponent.1 rfl (by linarith) hb'.2
  have he : 0 < (P₂.p-(-γ-2-ν₀))/2 := by linarith only [P₂.gain]
  obtain ⟨K,hK⟩ := sparse_gain (version_limit hl) (fun _ hy => version_density hl hy)
    hb P₂ hs hT hp he.le ((h.sparse he).version hl hs)
  exact ⟨_,by linarith only [P₂.gain,index P₂],K,RightPeak.congr hK (version_eq hl hs)⟩

end MassTime
end FengWangKac.Boltzmann.Continuation.Viscosity
