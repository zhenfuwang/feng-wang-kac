import FengWangKac.BoltzmannRightCostClosed

/-! # Two-sided divergence of the center dissipation near the singular set -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace RightCost
open MassTime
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
variable {F₂ : ℝ → ℝ} {z₂ β₁' σ₁' γ₃ : ℝ}

open WeightedPotentials LocalMass.Kato LocalMass.Kato.InteriorTrace

/-- The bound is uniform in a time neighborhood and on a whole tail of the
subsequence. In particular, the times need not be fixed before the index. -/
theorem escape (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (hs : s ∈ singular u) (B : ℝ) :
    ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 s, B < S.dissipation (φ z.1) z.2 := by
  have hδ : 0 < -2-γ-ν₀ := by linarith
  have he' : -2-γ-ν₀ < ν₀ := by linarith
  obtain ⟨n,hn⟩ := SliceBound.admissible S hb hc
  have ht := hs.1
  rw [SliceBound.singular_eq_inverse hl hb hc he hn] at hs
  obtain ⟨K,hK,hh⟩ := bounded_slices S hb (by linarith [S.soft.1]) hδ he'
    (s+1) (le_max_left 0 B) (n+1)
  apply by_contra
  intro h
  have hi : ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 s, z.2 ∈ Icc 0 (s+1) :=
    tendsto_snd.eventually (Icc_mem_nhds ht (lt_add_one s))
  obtain ⟨a,ha,hb'⟩ := exists_seq_forall_of_frequently ((not_eventually.mp h).and_eventually hi)
  apply hs.2 K hK.le
  rw [show -(γ+ν₀) = 2+(-2-γ-ν₀) by ring]
  exact close_inverse hl ht.le (tendsto_fst.comp ha) (tendsto_snd.comp ha)
    (fun i => (hb' i).2.1) (fun i =>
      hh _ _ (hb' i).2 ((le_of_not_gt (hb' i).1).trans (le_max_right _ _)))

theorem raw_escape (hl : S.Limit φ u) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hc : γ+ν₀ < -2) (he : -2 < γ+2*ν₀) (hs : s ∈ singular u) (B : ℝ) :
    ∀ᶠ t in 𝓝 s, ENNReal.ofReal B < S.limitCost φ t := by
  obtain ⟨_,hn,_,ht,hh⟩ := eventually_prod_iff.mp (escape hl hb hc he hs (2+max 0 B))
  filter_upwards [ht,lt_mem_nhds hs.1] with t h ht'
  by_cases hf : S.limitCost φ t = ⊤
  · rw [hf]
    exact ENNReal.ofReal_lt_top
  obtain ⟨n,h₁,h₂⟩ := ((S.cost_frequently ht' hf).and_eventually hn).exists
  have hb' := (hh h₂ h).trans_le h₁
  have hp : B < (S.limitCost φ t).toReal := by linarith only [hb',le_max_right (0:ℝ) B]
  have hp' : 0 < (S.limitCost φ t).toReal := by linarith only [hb',le_max_left (0:ℝ) B]
  exact ((ENNReal.ofReal_lt_ofReal_iff hp').mpr hp).trans_eq (ENNReal.ofReal_toReal hf)

end RightCost
end FengWangKac.Boltzmann.Continuation.Viscosity
