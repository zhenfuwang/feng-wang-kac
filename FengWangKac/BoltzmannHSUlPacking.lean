import FengWangKac.BoltzmannHSUlBurst

/-! # Charging separated burst times to disjoint intervals -/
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
theorem Burst.spend (h : Burst paths t) (hp : 0 < p)
    (hc : ∀ n, Charge (paths n) (fees n) α p K R B)
    (hr : r ∈ Ioc (0:ℝ) R) (ht : 2*r ≤ t) :
    ∀ᶠ n in atTop, r^α/2 ≤ fees n (t+r) - fees n (t-2*r) := by
  let k := min (p/2) 1
  have hk : 0 < k := lt_min (half_pos hp) one_pos
  have hr' := hr.1
  have ha : 0 < r^α := Real.rpow_pos_of_pos hr' _
  let X := (r^α/2*k)^(-p)⁻¹
  have hX : 0 < X := Real.rpow_pos_of_pos (by positivity) _
  filter_upwards [h r hr' X] with n hn
  obtain ⟨s,hs,v,hv⟩ := hn
  rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hs
  have he : (paths n s v)^(-p)/k ≤ r^α/2 := by
    refine (div_le_iff₀ hk).mpr ?_
    exact (Real.rpow_le_rpow_of_nonpos hX hv.le (neg_nonpos.mpr hp.le)).trans_eq
      (Real.rpow_inv_rpow (by positivity) (neg_neg_of_pos hp).ne)
  have hd := (hc n).bound r hr s (by linarith [hs.1]) v
  have hf := (hc n).increasing
  have h₁ := hf (show 0 ≤ t-2*r by linarith) (show 0 ≤ s-r by linarith [hs.1])
    (by linarith [hs.1])
  have h₂ := hf (show 0 ≤ s by linarith [hs.1]) (show 0 ≤ t+r by linarith)
    (by linarith [hs.2])
  change r^α ≤ (paths n s v)^(-p)/k + _ at hd
  linarith only [h₁,h₂,hd,he]

def Spaced (r : ℝ) (F : Finset ℝ) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, x ≠ y → 3*r ≤ dist x y

theorem packing (hr : 0 < r) (hm : MonotoneOn J (Ici 0)) (hT : 0 ≤ T)
    (hs : Spaced r F)
    (ht : ∀ x ∈ F, 2*r ≤ x ∧ x+r ≤ T)
    (hl : ∀ x ∈ F, d ≤ J (x+r) - J (x-2*r)) :
    F.card*d ≤ J T - J 0 := by
  induction F using Finset.induction_on_max generalizing T with
  | h0 =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    exact sub_nonneg.mpr (hm (show (0:ℝ) ≤ 0 from le_rfl) hT hT)
  | step y F hy ih =>
    have h₀ := Finset.mem_insert_self y F
    have h₁ := (ht y h₀).1
    have h₂ := (ht y h₀).2
    have h₃ := hl y h₀
    have hs' : Spaced r F := fun x hx z hz =>
      hs _ (Finset.mem_insert_of_mem hx) _ (Finset.mem_insert_of_mem hz)
    have ht' (x) (hx : x ∈ F) : 2*r ≤ x ∧ x+r ≤ y-2*r := by
      have he := hy x hx
      have hd := hs y h₀ x (Finset.mem_insert_of_mem hx) he.ne'
      rw [Real.dist_eq,abs_of_pos (sub_pos.mpr he)] at hd
      exact ⟨(ht x (Finset.mem_insert_of_mem hx)).1,by linarith only [hd]⟩
    have hi := ih (sub_nonneg.mpr h₁) hs' ht'
      (fun x hx => hl x (Finset.mem_insert_of_mem hx))
    have hj := hm (show 0 ≤ y+r by linarith) hT h₂
    rw [Finset.card_insert_of_notMem (fun h => (hy y h).false),Nat.cast_add,Nat.cast_one]
    linarith only [hi,hj,h₃]

theorem burst_count (hp : 0 < p)
    (hc : ∀ n, Charge (paths n) (fees n) α p K R B)
    (hr : r ∈ Ioc (0:ℝ) R) (hT : 0 ≤ T) (hs : Spaced r F)
    (ht : ∀ x ∈ F, 2*r ≤ x ∧ x+r ≤ T) (hb : ∀ x ∈ F, Burst paths x) :
    F.card*r^α ≤ 2*K*(T+B) := by
  have hl : ∀ᶠ n in atTop, ∀ x ∈ F, r^α/2 ≤ fees n (x+r) - fees n (x-2*r) :=
    F.eventually_all.mpr fun x hx => (hb x hx).spend hp hc hr (ht x hx).1
  obtain ⟨n,hn⟩ := hl.exists
  have hu := (packing hr.1 (hc n).increasing hT hs ht hn).trans ((hc n).budget T hT)
  linarith only [hu]

end FengWangKac.Boltzmann.Continuation.Partial
