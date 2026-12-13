/-!
  Example 120: TCP Connection States

  The connection state machine of TCP, following the state diagram of RFC 793,
  driven by application and network events. A connection is a current state and
  a count of the data segments it has sent. Events that do not apply to the
  current state are ignored: the state does not change.

  The modelled events are: passive open, active open (sending a SYN), receiving
  a SYN, a SYN-ACK, an ACK, a FIN, or a FIN-ACK, the application closing the
  connection, the 2MSL timer expiring, and sending data. The reset segment is not
  modelled.

  To be proven:
  * every change of state made by one event is a transition of the RFC diagram;
  * data is counted as sent only in the established state;
  * from any state there is a sequence of events that reaches the closed state.
-/

/-- The states of a TCP connection. -/
inductive TcpState where
  /-- No connection. -/
  | closed
  /-- Waiting for an incoming connection request. -/
  | listen
  /-- A SYN was sent, waiting for the peer's SYN-ACK. -/
  | synSent
  /-- A SYN was received and answered, waiting for the final ACK. -/
  | synReceived
  /-- The connection is open and data can flow. -/
  | established
  /-- The application closed, the FIN is sent, waiting for an ACK or a FIN. -/
  | finWait1
  /-- Our FIN was acknowledged, waiting for the peer's FIN. -/
  | finWait2
  /-- The peer closed, waiting for the application to close. -/
  | closeWait
  /-- Both sides closed at the same time, waiting for the ACK of our FIN. -/
  | closing
  /-- Our FIN was sent after the peer closed, waiting for its ACK. -/
  | lastAck
  /-- Waiting long enough to make sure the peer received the final ACK. -/
  | timeWait
  deriving DecidableEq, Repr

/-- The events that can happen to a connection. -/
inductive TcpEvent where
  /-- The application asks to listen for connections. -/
  | passiveOpen
  /-- The application asks to connect, and a SYN is sent. -/
  | activeOpen
  /-- A SYN segment arrives from the peer. -/
  | recvSyn
  /-- A SYN-ACK segment arrives from the peer. -/
  | recvSynAck
  /-- An ACK segment arrives from the peer. -/
  | recvAck
  /-- A FIN segment arrives from the peer. -/
  | recvFin
  /-- A FIN-ACK segment arrives from the peer. -/
  | recvFinAck
  /-- The application closes the connection. -/
  | close
  /-- The time-wait timer expires. -/
  | timeout
  /-- The application sends a data segment. -/
  | sendData
  deriving DecidableEq, Repr

/-- A TCP connection: its current state and the number of data segments it has sent. -/
structure Conn where
  /-- The current state. -/
  state : TcpState
  /-- The number of data segments sent on this connection. -/
  dataSent : Nat
  deriving Repr

/-- The state reached from `s` on the event `e`, if the RFC diagram has such a transition. -/
def nextState : TcpState → TcpEvent → Option TcpState
  | .closed, .passiveOpen => some .listen
  | .closed, .activeOpen => some .synSent
  | .listen, .recvSyn => some .synReceived
  | .listen, .activeOpen => some .synSent
  | .listen, .close => some .closed
  | .synSent, .recvSynAck => some .established
  | .synSent, .recvSyn => some .synReceived
  | .synSent, .close => some .closed
  | .synReceived, .recvAck => some .established
  | .synReceived, .close => some .finWait1
  | .established, .close => some .finWait1
  | .established, .recvFin => some .closeWait
  | .finWait1, .recvAck => some .finWait2
  | .finWait1, .recvFin => some .closing
  | .finWait1, .recvFinAck => some .timeWait
  | .finWait2, .recvFin => some .timeWait
  | .closeWait, .close => some .lastAck
  | .closing, .recvAck => some .timeWait
  | .lastAck, .recvAck => some .closed
  | .timeWait, .timeout => some .closed
  | _, _ => none

/-- Apply one event to a connection. Sending data is only possible in the established state; other events not applicable to the current state leave the connection unchanged. -/
def step (c : Conn) (e : TcpEvent) : Conn :=
  match e with
  | .sendData =>
    if c.state = .established then { c with dataSent := c.dataSent + 1 } else c
  | _ =>
    match nextState c.state e with
    | some s => { c with state := s }
    | none => c

/-- The transitions of the TCP state diagram of RFC 793, as pairs (from, to). -/
def rfcEdges : List (TcpState × TcpState) :=
  [(.closed, .listen), (.closed, .synSent),
   (.listen, .synReceived), (.listen, .synSent), (.listen, .closed),
   (.synSent, .established), (.synSent, .synReceived), (.synSent, .closed),
   (.synReceived, .established), (.synReceived, .finWait1),
   (.established, .finWait1), (.established, .closeWait),
   (.finWait1, .finWait2), (.finWait1, .closing), (.finWait1, .timeWait),
   (.finWait2, .timeWait), (.closeWait, .lastAck), (.closing, .timeWait),
   (.lastAck, .closed), (.timeWait, .closed)]



/-- Any single event either leaves the state unchanged or moves it along a transition of the RFC diagram. -/
theorem transitions_follow_rfc (c : Conn) (e : TcpEvent) :
    (step c e).state = c.state ∨ (c.state, (step c e).state) ∈ rfcEdges := by
  obtain ⟨st, n⟩ := c
  cases st <;> cases e <;> simp [step, nextState, rfcEdges]

/-- The number of sent data segments increases only when the connection is established. -/
theorem data_only_when_established (c : Conn) (e : TcpEvent)
    (h : c.dataSent < (step c e).dataSent) : c.state = .established := by
  obtain ⟨st, n⟩ := c
  cases st <;> cases e <;> simp_all [step, nextState]

/-- From every state there is a sequence of events that brings the connection to the closed state. -/
theorem can_always_close (s : TcpState) :
    ∃ evs : List TcpEvent, (evs.foldl step { state := s, dataSent := 0 }).state = .closed := by
  cases s with
  | closed => exact ⟨[], by decide⟩
  | listen => exact ⟨[.close], by decide⟩
  | synSent => exact ⟨[.close], by decide⟩
  | synReceived => exact ⟨[.close, .recvFinAck, .timeout], by decide⟩
  | established => exact ⟨[.close, .recvFinAck, .timeout], by decide⟩
  | finWait1 => exact ⟨[.recvFinAck, .timeout], by decide⟩
  | finWait2 => exact ⟨[.recvFin, .timeout], by decide⟩
  | closeWait => exact ⟨[.close, .recvAck], by decide⟩
  | closing => exact ⟨[.recvAck, .timeout], by decide⟩
  | lastAck => exact ⟨[.recvAck], by decide⟩
  | timeWait => exact ⟨[.timeout], by decide⟩
