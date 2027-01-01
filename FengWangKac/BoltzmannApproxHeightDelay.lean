import FengWangKac.BoltzmannApproxHeightDamping
import FengWangKac.BoltzmannHSUlInverse

/-! # A uniform waiting time for the maximum, independent of the starting height -/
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

theorem delay (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : 0 < d) (hT : d ≤ T) (hq : 0 < q) (hX : 0 < X) (hs : X^(-q) < q/2*d)
    (h : ∀ t ∈ Icc (T-d) T, ∀ v, (∀ w, u t w ≤ u t v) → X ≤ u t v →
      softQ b γ (u t) v ≤ -(u t v)^(1+q)) :
    ∀ v, u T v ≤ X := by
  let p := q/2
  let k := X^(-q)/d
  let H := fun t => k*X^(q-p)*(t-(T-d))
  have hp : 0 < p := half_pos hq
  have hk : 0 < k := by unfold k; positivity
  have he : H T = X^(-p) := by
    unfold H k
    rw [sub_sub_cancel,div_mul_eq_mul_div,div_mul_cancel₀ _ hd.ne',
      ← Real.rpow_add hX,show -q+(q-p) = -p by ring]
  have h₀ : H 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (sub_nonpos.mpr (sub_nonneg.mpr hT))
  have h₁ (t) (ht : t ∈ Icc (0:ℝ) T) : H t ≤ X^(-p) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (by positivity)
  intro v
  apply (Real.rpow_le_rpow_iff_of_neg hX ((hu.slice T (right_mem_Icc.mpr hu.time)).density.pos v)
    (neg_neg_of_pos hp)).mp
  rw [← he]
  refine Partial.inverse_bound hu hb hγ hp (half_lt_self hq) ((div_lt_iff₀ hd).mpr hs)
    hX (by unfold H; fun_prop) h₀ h₁ ?_ T (right_mem_Icc.mpr hu.time) v
  intro t ht ht'
  have hw : T-d < t := by
    by_contra! hz
    exact ht'.not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hz))
  refine ⟨0,?_,fun w hm hx => ?_⟩
  · simpa only [mul_one,mul_zero,sub_zero,H] using
      (((hasDerivWithinAt_id t (Icc 0 T)).sub_const (T-d)).const_mul (k*X^(q-p)))
  simpa only [zero_mul,zero_sub] using h t ⟨hw.le,ht.2⟩ w hm hx

theorem smooth (S : Scheme b γ f) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hu : ν₀ < 1) (hd : 0 < d) (hP : 0 < P) :
    ∃ M > (0:ℝ), ∀ i, ∀ T ≥ d,
      (∀ t ∈ Icc (T-d) T, ∀ v, Continuation.loss (exponent γ i) (S.path i t) v ≤ P) →
        ∀ v, S.path i T v ≤ M := by
  let q := ν₀/5
  have hq : 0 < q := by unfold q; linarith [hb.exponent.1]
  obtain ⟨M,hM,hm⟩ := peaks S hb hu hP
  obtain ⟨X,hX,hs⟩ := ((eventually_ge_atTop M).and
    ((tendsto_rpow_neg_atTop hq).eventually (gt_mem_nhds (by positivity : 0 < q/2*d)))).exists
  have hp := zero_lt_one.trans_le (hM.trans hX)
  refine ⟨X,hp,fun i T ht hl => ?_⟩
  obtain ⟨_,_,_,_,_,he⟩ := S.regular i T (hd.le.trans ht)
  exact delay he (S.first_law i).folded (S.kinetic i) hd ht hq hp hs fun t hy v hv hx =>
    hm i t ((sub_nonneg.mpr ht).trans hy.1) v hv (hX.trans hx) (hl t hy v)

end ApproximationHeight
end FengWangKac.Boltzmann.Continuation.Viscosity
