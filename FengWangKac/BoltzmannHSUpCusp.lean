import FengWangKac.BoltzmannHSUpInformation

/-! # Fisher information cannot approach its left trace too rapidly at blow-up -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Fisher

theorem FiniteLife.cusp (he : FiniteLife b γ f T) (hf : Datum f C a L)
    (H : Balance γ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hp : σ*k < p) (hq : p < q) (hu : q < ν₀*k) :
    ∃ R > (0:ℝ), ∃ c > (0:ℝ), ∃ K > (0:ℝ), ∀ r ∈ Ioo 0 R,
      c*(r/2)^(p/q) ≤ K*(r + 2*(information (branch b γ f (T-r))-leftInformation b γ f T)) := by
  have hp' := (mul_pos H.positive H.exponent).trans hp
  let d := min (p/2) 1
  have hd' : 0 < d := lt_min (half_pos hp') one_pos
  obtain ⟨G,hG,M,hM,hm⟩ := drift H hp hq hu hb b.second_pos f
  have hM' := one_pos.trans_le hM
  refine ⟨min T (M^(-q)),lt_min he.1 (Real.rpow_pos_of_pos hM' _),d/2,half_pos hd',
    p*G,mul_pos hp' hG,?_⟩
  rintro r ⟨hr,hr'⟩
  have hrT := hr'.trans_le (min_le_left _ _)
  have hrM := hr'.trans_le (min_le_right _ _)
  obtain ⟨t,ht,v,hv⟩ := he.hit hf hb H.soft (show T-r/2 ∈ Ioo 0 T from
    ⟨by linarith,by linarith⟩) hp' (show 0 < d/2*(r/2)^(p/q) by positivity)
  have ht' : t ∈ Ioo 0 T := ⟨by linarith only [ht.1,hr,hrT],ht.2⟩
  obtain ⟨hi,_,_,_,_,_,hq'⟩ := he.before hb.folded H.soft ht'
  have hm' := hm (Dominates.refl hb) H.soft le_rfl hg hd hq' hi
  have hs : T-r ∈ Icc 0 t := ⟨(sub_pos.mpr hrT).le,by linarith only [ht.1,hr]⟩
  have hx : r/2 ≤ t-(T-r) := by linarith only [ht.1]
  have hx' : t-(T-r) ≤ r := by linarith only [ht.2]
  have ha := backward_bound hq' hb.folded H.soft hp' hq (show d ∈ Ioc 0 1 from
    ⟨hd',min_le_right _ _⟩) ((min_le_left _ _).trans_lt (half_lt_self hp'))
    hM' hG hm' (show t-(T-r) ∈ Ioc 0 (M^(-q)) from
      ⟨(half_pos hr).trans_le hx,hx'.trans hrM.le⟩) (sub_le_self _ hs.1) v
  rw [sub_sub_cancel] at ha
  have hl := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (half_pos hr).le hx
    (div_nonneg hp'.le (hp'.trans hq).le)) hd'.le
  have hz : action b γ (branch b γ f) t - action b γ (branch b γ f) (T-r) ≤
      r + 2*(information (branch b γ f (T-r))-leftInformation b γ f T) :=
    (action_le hq' hb H.soft hg hd hs).trans (add_le_add hx' (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (leftInformation_le ht') _) (by norm_num)))
  linarith only [ha,hv,hl,mul_le_mul_of_nonneg_left hz (mul_pos hp' hG).le]

theorem ratio_below (H : Balance γ ν₀ σ k) (hα : σ/ν₀ < α) :
    ∃ p q : ℝ, σ*k < p ∧ p < q ∧ q < ν₀*k ∧ p/q < α := by
  by_contra! hn
  have he := dimension_ratio (d := ENNReal.ofReal α) H
    fun p q hp hq hu => ENNReal.ofReal_le_ofReal (hn p q hp hq hu)
  exact hα.not_ge ((ENNReal.ofReal_le_ofReal_iff (div_nonneg H.positive.le H.angle.1.le)).mp he)

end FengWangKac.Boltzmann.Continuation.Partial
