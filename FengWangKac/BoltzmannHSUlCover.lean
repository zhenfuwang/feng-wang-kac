import FengWangKac.BoltzmannHSUlPacking

/-! # From packing estimates to quantitative finite covers -/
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
theorem net_of_packing (hr : 0 < r)
    (h : ∀ F : Finset ℝ, Spaced r F → (∀ x ∈ F, x ∈ E) → F.card*r^α ≤ K) :
    ∃ F : Finset ℝ, F.card*r^α ≤ K ∧ E ⊆ ⋃ x : F, Metric.ball (x:ℝ) (3*r) := by
  classical
  let P (n : ℕ) := ∃ F : Finset ℝ, Spaced r F ∧ (∀ x ∈ F, x ∈ E) ∧ F.card = n
  have h₀ : P 0 := ⟨∅,by simp [Spaced],by simp,by simp⟩
  obtain ⟨N,hN⟩ := exists_nat_gt (K/r^α)
  have hc (n : ℕ) (hn : P n) : n ≤ N := by
    obtain ⟨F,hs,ht,rfl⟩ := hn
    have he := ((le_div_iff₀ (Real.rpow_pos_of_pos hr α)).mpr (h F hs ht)).trans hN.le
    exact_mod_cast he
  obtain ⟨F,hs,ht,hf⟩ := Nat.findGreatest_spec (Nat.zero_le N) h₀
  refine ⟨F,h F hs ht,?_⟩
  intro y hy
  by_contra hh
  have hfar (x) (hx : x ∈ F) : 3*r ≤ dist y x :=
    le_of_not_gt fun hz => hh (mem_iUnion.mpr ⟨⟨x,hx⟩,hz⟩)
  have hnot : y ∉ F := by
    intro h
    have h' := hfar y h
    rw [dist_self] at h'
    linarith
  have hi : Spaced r (insert y F) := by
    intro x hx z hz he
    rcases Finset.mem_insert.mp hx with rfl|hxf <;> rcases Finset.mem_insert.mp hz with rfl|hzf
    · exact (he rfl).elim
    · exact hfar _ hzf
    · rw [dist_comm]
      exact hfar _ hxf
    exact hs x hxf z hzf he
  have he : P (F.card+1) := by
    refine ⟨insert y F,hi,?_,Finset.card_insert_of_notMem hnot⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact hy
    exact ht x hx
  exact (Nat.lt_succ_self F.card).not_ge ((Nat.le_findGreatest (hc _ he) he).trans_eq hf.symm)

theorem burst_cover (hp : 0 < p)
    (hc : ∀ n, Charge (paths n) (fees n) α p K R B)
    (hr : r ∈ Ioc (0:ℝ) R) (hT : 0 ≤ T)
    (he : ∀ x ∈ E, 2*r ≤ x ∧ x+r ≤ T) (hb : ∀ x ∈ E, Burst paths x) :
    ∃ F : Finset ℝ, F.card*r^α ≤ 2*K*(T+B) ∧ E ⊆ ⋃ x : F, Metric.ball (x:ℝ) (3*r) :=
  net_of_packing hr.1 fun _ hs ht =>
    burst_count hp hc hr hT hs (fun x hx => he x (ht x hx)) (fun x hx => hb x (ht x hx))

end FengWangKac.Boltzmann.Continuation.Partial
