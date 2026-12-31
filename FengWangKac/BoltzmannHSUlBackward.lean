import FengWangKac.BoltzmannHSUlAction

/-! # Quantitative backward estimate at every time and every velocity -/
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
theorem backward_bound (hu : LogSolution b γ u T c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : 0 < p) (hq : p < q) (hk : k ∈ Ioc (0:ℝ) 1) (hkp : k < p)
    (hM : 0 < M) (hG : 0 < G) (hd : ∀ t ∈ Icc 0 T, Drift b γ p q G M (u t))
    (hr : r ∈ Ioc (0:ℝ) (M^(-q))) (ht : r ≤ T) (v : Velocity) :
    k*r^(p/q) ≤ (u T v)^(-p)+p*(G*(action b γ u T-action b γ u (T-r))) := by
  let X := r^(-q)⁻¹
  have hr' := hr.1
  have hq' := hp.trans hq
  have hX : 0 < X := Real.rpow_pos_of_pos hr' _
  have hi : X^(-q) = r := Real.rpow_inv_rpow hr'.le (neg_neg_of_pos hq').ne
  have he : M ≤ X := (Real.rpow_le_rpow_iff_of_neg hX hM (neg_neg_of_pos hq')).mp
    (hi.trans_le hr.2)
  have hδ (t) (ht : t ∈ Icc 0 T) : Drift b γ p q G X (u t) :=
    fun v hv hh => hd t ht v hv (he.trans hh)
  have ha := action_control hu hb hγ hp hq hk hkp hX hG hδ
    (show T-r ∈ Icc 0 T from ⟨sub_nonneg.mpr ht,sub_le_self _ hr'.le⟩)
    (by rw [hi,sub_sub_cancel]) v
  refine le_trans (le_of_eq ?_) ha
  rw [sub_sub_cancel,mul_assoc]
  have hz : X^(q-p)*r = r^(p/q) := by
    change (r^(-q)⁻¹)^(q-p)*r = _
    rw [← Real.rpow_mul hr'.le,← Real.rpow_add_one hr'.ne']
    congr 1
    field_simp
    ring
  rw [hz]

/-- A nondecreasing real function with bounded growth pays for every large
value of the trajectory on each sufficiently short backward interval. -/
structure Charge (u : ℝ → Velocity → ℝ) (J : ℝ → ℝ) (α p K R B : ℝ) : Prop where
  increasing : MonotoneOn J (Ici 0)
  budget : ∀ T ≥ 0, J T-J 0 ≤ K*(T+B)
  bound : ∀ r ∈ Ioc (0:ℝ) R, ∀ T ≥ r, ∀ v,
    r^α ≤ (u T v)^(-p) / (min (p/2) 1) + (J T-J (T-r))

theorem charge (hu : Regular b γ u)
    (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hs : γ^2 ≤ 4*Λ)
    (hp : 0 < p) (hq : p < q) (hM : 0 < M) (hG : 0 < G)
    (hd : ∀ t ≥ 0, Drift b γ p q G M (u t)) :
    ∃ J, Charge u J (p/q) p (p*G/(min (p/2) 1)) (M^(-q)) (2*Fisher.information (u 0)) := by
  let k := min (p/2) 1
  have hk : 0 < k := lt_min (half_pos hp) one_pos
  let K := p*G/k
  have hK : 0 < K := by unfold K; positivity
  refine ⟨fun t => K*action b γ u t,?_,?_,?_⟩
  · intro t ht T hT htt
    obtain ⟨_,_,_,_,_,h⟩ := hu T hT
    exact mul_le_mul_of_nonneg_left ((action_increasing h hb.folded hγ).monotoneOn
      ⟨ht,htt⟩ (right_mem_Icc.mpr h.time) htt) hK.le
  · intro T hT
    obtain ⟨_,_,_,_,_,h⟩ := hu T hT
    simp only [action,intervalIntegral.integral_same,add_zero,mul_zero,sub_zero]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (Fisher.Center.bound h hb hγ hg hs
      (right_mem_Icc.mpr hT))) hK.le
  · intro r hr T ht v
    obtain ⟨_,_,_,_,_,h⟩ := hu T (hr.1.le.trans ht)
    have ha := backward_bound h hb.folded hγ hp hq
      (show k ∈ Ioc (0:ℝ) 1 from ⟨hk,min_le_right _ _⟩)
      ((min_le_left _ _).trans_lt (half_lt_self hp)) hM hG (fun t ht => hd t ht.1) hr ht v
    change _ ≤ _ / k + (p*G/k*_ - p*G/k*_)
    field_simp
    linarith only [ha]

end FengWangKac.Boltzmann.Continuation.Partial
