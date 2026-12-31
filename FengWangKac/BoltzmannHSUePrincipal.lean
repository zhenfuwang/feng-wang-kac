import FengWangKac.BoltzmannHSUeCross

/-! # High-order maximum principle at a fixed angular sample -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

def errorConstant (d : ℕ) (M : ℝ) :=
  (4 + 36*2^(d+2+2)) * (budget 8 (d+2) M)^2

theorem errorConstant_nonneg (d : ℕ) (M : ℝ) : 0 ≤ errorConstant d M := by
  unfold errorConstant; positivity

theorem principal (hγ : VerySoft γ) (hs : FoldAngle s) (hm : ∀ w, g w ≤ g v)
    (hn : ∀ w, 0 ≤ f w) (hf : Size 8 K f) (hv : |g v| ≤ B) (X : Spin) :
    Third.mirror γ s X g v * f (partner v X) + penalty f g v s X ≤
      4 * K * B * s^2 * (spinWeight X*tail 8 (partner v X)) := by
  have hB := (abs_nonneg _).trans hv
  have hK := (abs_nonneg _).trans (hf.bound 0)
  have ht := tail_pos 8 (partner v X)
  have hg := hs.gain_ge hγ
  have hd := ((le_abs_self _).trans (hs.gain_defect hγ)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.sin_nonneg (sin_le hs.1.le) 2) zero_le_two)
  have h₀ : Third.mirror γ s X g v + (g v - g (v+recoil s X)) ≤ 4*B*s^2 := by
    have hi := (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hv)
      (sub_nonneg.mpr hg)).trans (mul_le_mul_of_nonneg_right hd hB)
    unfold Third.mirror
    linarith only [mul_le_mul_of_nonneg_left (hm (v+recoil s X)) (sub_nonneg.mpr hg),
      mul_le_mul_of_nonneg_left (hm (v+ -recoil s X)) (zero_le_one.trans hg),hi]
  change _ + (g v-g (v+recoil s X))*f (partner v X) ≤ _
  rw [← add_mul]
  refine (mul_le_mul h₀ ((le_abs_self _).trans (hf _)) (hn _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (spinWeight_one X)
    (by positivity : 0 ≤ K*B*s^2*tail 8 (partner v X))]

theorem Holder.base (hf : Holder 8 α M (d+2) f) (ha : α ∈ Icc (0:ℝ) 1) :
    Size 8 (budget 8 (d+2) M) f := by
  have hi := hf.length_bound ha (h := 1) ⟨zero_lt_one,le_rfl⟩ (fits_nil _) (d := d+2)
    (by simp)
  simpa only [Real.one_rpow,mul_one,branch] using hi

theorem Holder.high (hf : Holder 8 α M (d+2) f) (ha : α ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioc (0:ℝ) 1) (hw : Fits xs h) (hn : d+2 < xs.length)
    (hi : xs.length ≤ d+2+2) :
    Size 8 (budget 8 (d+2) M*h^(order (d+2) α)) (branch xs f) := by
  intro w
  simpa only [rate_high ha.2 hn] using hf.length_bound ha hh hw hi w

theorem Holder.sample (hf : Holder 8 α M (d+2) f) (ha : α ∈ Icc (0:ℝ) 1)
    (hh : h ∈ Ioc (0:ℝ) 1) (hw : Fits xs h) (hn : xs.length = d+2+2)
    (hpos : ∀ w, 0 ≤ f w) (hm : ∀ w, branch xs f w ≤ branch xs f v)
    (hγ : VerySoft γ) (hs : FoldAngle s) (hν : ν₀ ∈ Ioo (0:ℝ) 2) (X : Spin) :
    branch xs (Third.paired γ s X f) v + penalty f (branch xs f) v s X ≤
      (errorConstant d M*(weight ν₀ s * h^(target d α ν₀))) *
         (spinWeight X*tail 8 (partner v X)) := by
  let K := budget 8 (d+2) M
  have h₀ := hh.1
  have hK := budget_nonneg 8 (d+2) hf.nonneg
  have h₁ := weight_pos hs ν₀
  have h₂ := bulkTerm_nonneg K X (partner v X)
  have hr : Rule (Third.mirror γ s X f) (fun w => f (partner w X)) v h
      (bulkTerm K X (partner v X) * (weight ν₀ s*h^(target d α ν₀))) xs.length 1 := by
    rw [hn]
    exact hf.product ha hh hγ hs hν X v
  have hu := (le_abs_self _).trans (product_except hw hr (by positivity))
  rw [mirror_branch,hn] at hu
  have hi := principal hγ hs hm hpos (hf.base ha)
    ((hf.high ha hh hw (by omega) hn.le).bound v) X
  have hp := (tail_pos 8 (partner v X)).le
  have hx := zero_le_one.trans (spinWeight_one X)
  have ht := mul_le_mul_of_nonneg_left (power_weight hh hs hν (le_refl (order (d+2) α)))
    (by positivity : 0 ≤ K^2*spinWeight X*tail 8 (partner v X))
  unfold bulkTerm K at hu ht
  unfold errorConstant Third.paired
  linarith only [hu,hi,ht]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
