import FengWangKac.BoltzmannApproxHeightAlgebra

/-! # Superlinear decrease at all large maxima under a frequency bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace ApproximationHeight
open Partial Fisher.LocalCap ApproximationCaps

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}

variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
variable {b₁ b' : Angular} {β₁ : ℝ → ℝ} {ν₁ l₁ D₁ c₁ C₁ G₁ N₁ j₁ θ₁ : ℝ}
variable {K' : ℝ}

theorem moderate (hb : PowerAngles b β ν₀ (π/2) l D)
    (hY : 0 < Y) (hP : 0 < P) (K B : ℝ) :
    ∃ M ≥ (1:ℝ), ∀ ⦃b' : Angular⦄ ⦃γ c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      Dominates b b' Y → VerySoft γ → LogSlice f c C a A L →
      Expected volume (Relaxation.weight 2 f) K → Expected volume (fun w => f w^3) B →
      ∀ v, (∀ w, f w ≤ f v) → M ≤ f v → bracket v ≤ (f v)^(ν₀/5) →
        Continuation.loss γ f v ≤ P → softQ b' γ f v ≤ -((f v)^(1+ν₀/5)) := by
  obtain ⟨R,U,h⟩ := cuts K B
  let d := bandCost l 1 ν₀ * U^(-ν₀)
  have hd := mul_pos (bandCost_pos hb.lower_pos zero_lt_one ν₀)
    (Real.rpow_pos_of_pos h.angular (-ν₀))
  have hν := hb.exponent.1
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop (4*U/π)).and ((tendsto_rpow_atTop
      (by positivity : 0 < ν₀/5)).eventually (eventually_ge_atTop ((4*P*Y+2)/(d*damping R))))))
  refine ⟨M,(hM M le_rfl).1,?_⟩
  intro b' γ c C a A L f ho hγ hf hk hB v hm ht hx hl
  obtain ⟨hv,h₁,h₂⟩ := hM (f v) ht
  have hp := hf.density.pos v
  have hu := h.angular
  have ha := damping_pos h.radius
  have hX := bracket_pos v
  have hi : 2*(U/f v) ≤ π/2 := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    linarith only [(div_le_iff₀ pi_pos).mp h₁]
  have hh := Partial.collision ho hb hγ hf (div_pos hu hp) hi
    (show 0 ≤ damping R*f v/bracket v^3 by positivity)
    (fun _ hs => h.drift_bound hγ hs hf.density hf.continuous hm hk hB)
  have hz : bandCost l 1 ν₀ * (U/f v)^(-ν₀) = d * (f v)^ν₀ := by
    rw [Real.div_rpow hu.le hp.le,Real.rpow_neg hp.le,div_inv_eq_mul]
    unfold d
    ring
  rw [hz] at hh
  exact absorb hν hv hX hx hP hY hd ha hl h₂ hh

theorem peaks (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hP : 0 < P) :
    ∃ M ≥ (1:ℝ), ∀ i t, 0 ≤ t → ∀ v, (∀ w, S.path i t w ≤ S.path i t v) →
      M ≤ S.path i t v → Continuation.loss (exponent γ i) (S.path i t) v ≤ P →
      softQ (S.law i) (exponent γ i) (S.path i t) v ≤ -((S.path i t v)^(1+ν₀/5)) := by
  have hY := add_pos b.second_pos S.extra.second_pos
  obtain ⟨K,_,hK⟩ := S.moments 2
  obtain ⟨M,hM,hm⟩ := moderate hb hY hP K (Fisher.cubicCap f)
  obtain ⟨n,hn,h⟩ := Partial.fast hb hY S.soft
    (by linarith [hb.exponent.1] : 0 < ν₀/5) (by linarith : ν₀/5 < 1) K (Fisher.cubicCap f)
  obtain ⟨K',_,hK'⟩ := S.moments n
  obtain ⟨N,_,hh⟩ := h K'
  refine ⟨max M N,hM.trans (le_max_left _ _),fun i t ht v hv hw hl => ?_⟩
  obtain ⟨_,_,_,_,_,hs⟩ := S.slice i ht
  have ho := Dominates.of_scheme S i
  have hγ := S.kinetic i
  have hk : Expected volume (Relaxation.weight 2 (S.path i t)) K :=
    ⟨Relaxation.weight_int hs (by decide),hK i t ht⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hw
  rcases le_total (bracket v) ((S.path i t v)^(ν₀/5)) with hx|hx
  · exact hm ho hγ hs hk (S.cubic i ht) v hv h₁ hx hl
  exact hh ho hγ (exponent_range S.below i).1.le hs hk (S.cubic i ht)
    ⟨Relaxation.weight_int hs hn,hK' i t ht⟩ v hv h₂ hx

end ApproximationHeight
end FengWangKac.Boltzmann.Continuation.Viscosity
